/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.ReflectFast

/-!
# Refinement of the fast RUP check

Proves that the array-based RUP check `Fast.verifyFRupBool` computes the same
Boolean as the verified `verifyRupBool` on the decoded constraints, for
well-formed fast constraints (`FWF`: parallel arrays of equal size) and a fast
database related id by id to the verified one (`DBRel`).
-/

namespace PBCatcher.Reflect.Fast

open PBCatcher.Reflect

/-! ### Generic loop lemmas (pure loops in `Id`) -/

theorem forIn_Id_yield {α β : Type} (L : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (g : α → β → β)
    (h : ∀ a b, f a b = pure (.yield (g a b))) :
    forIn L init f = pure (L.foldl (fun b a => g a b) init) := by
  induction L generalizing init with
  | nil => rfl
  | cons x xs ih => simp [List.forIn_cons, h, ih]

theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

/-! ### Decoding -/

/-- The `i`-th term of a fast constraint, decoded. -/
def termAt (c : FConstr) (i : Nat) : Sat.PB.Term := (c.coeffs[i]!, decLit c.lits[i]!)

theorem foldl_cons_rev {α β : Type} (g : α → β) (L : List α) (acc : List β) :
    L.foldl (fun b a => g a :: b) acc = (L.map g).reverse ++ acc := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem range'_rev_map {β : Type} (f : Nat → β) (n : Nat) :
    ((List.range' 0 n).map (fun k => f (n - 1 - k))).reverse = (List.range' 0 n).map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_reverse, List.length_map, List.length_range'] at h1 h2
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range', List.length_map,
      List.length_range']
    congr 1
    omega

theorem fromFConstr_eq (c : FConstr) :
    fromFConstr c = ⟨(List.range' 0 c.coeffs.size).map (termAt c), c.degree⟩ := by
  simp only [fromFConstr, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [forIn_Id_yield _ _ _ (fun k r => termAt c (c.coeffs.size - 1 - k) :: r)
    (by intro a b; rfl)]
  simp only [foldl_cons_rev, List.append_nil, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [range'_rev_map (termAt c)]
  rfl

theorem fromFConstr_terms (c : FConstr) :
    (fromFConstr c).terms = (List.range' 0 c.coeffs.size).map (termAt c) := by
  rw [fromFConstr_eq]

theorem fromFConstr_degree (c : FConstr) : (fromFConstr c).degree = c.degree := by
  rw [fromFConstr_eq]

theorem decLit_var (l : Nat) : (decLit l).var = l / 2 := by
  simp only [decLit, PBCatcher.litOfCode]
  split <;> rfl

theorem Array.toList_eq_range'_map {α : Type} [Inhabited α] (a : Array α) :
    a.toList = (List.range' 0 a.size).map (fun i => a[i]!) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [Array.length_toList] at h1
    simp [h1]

/-! ### Hint resolution -/

/-- List form of `rupFHintConstrs`. -/
def resolveF (nf : FConstr) (fdb : Std.HashMap Nat FConstr) :
    List PBCatcher.RupHint → Option (List FConstr)
  | [] => some []
  | h :: hs => match (match h with | .negC => some nf | .id n => fdb[n]?),
      resolveF nf fdb hs with
    | some c, some cs => some (c :: cs)
    | _, _ => none

theorem rupFHintConstrs_eq (nf : FConstr) (hints : List PBCatcher.RupHint)
    (fdb : Std.HashMap Nat FConstr) :
    rupFHintConstrs nf hints fdb = (resolveF nf fdb hints).map (fun l => l.toArray) := by
  simp only [rupFHintConstrs]
  rw [show (fun l : List FConstr => l.toArray) =
    fun l => (Array.mkEmpty hints.length : Array FConstr) ++ l.toArray by
      funext l; simp [Array.mkEmpty]]
  generalize Array.mkEmpty hints.length = arr0
  induction hints generalizing arr0 with
  | nil => simp [resolveF]
  | cons h hs ih =>
    cases h with
    | negC =>
      simp only [List.forIn_cons, resolveF, pure_bind]
      rw [ih]
      cases resolveF nf fdb hs <;> simp
    | id n =>
      simp only [List.forIn_cons, resolveF]
      cases hn : fdb[n]? with
      | none => rfl
      | some c =>
        simp only [pure_bind]
        rw [ih]
        cases resolveF nf fdb hs <;> simp

/-! ### Well-formedness and database relation -/

/-- Well-formed fast constraint: the parallel arrays have equal size. -/
def FWF (c : FConstr) : Prop := c.coeffs.size = c.lits.size

/-- Every constraint of the fast database is well-formed. -/
def DBWF (fdb : Std.HashMap Nat FConstr) : Prop := ∀ (id : Nat) c, fdb[id]? = some c → FWF c

/-- The fast database decodes id by id to the verified one. -/
def DBRel (fdb : Std.HashMap Nat FConstr) (db : Std.HashMap Nat Constr) : Prop :=
  ∀ id : Nat, (fdb[id]?).map fromFConstr = db[id]?

theorem DBRel_erase {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (h : DBRel fdb db) (k : Nat) : DBRel (fdb.erase k) (db.erase k) := by
  intro id
  rw [Std.HashMap.getElem?_erase, Std.HashMap.getElem?_erase]
  split
  · rfl
  · exact h id

theorem litCode_inj {a b : Sat.PB.Literal} (h : PBCatcher.litCode a = PBCatcher.litCode b) :
    a = b := by
  cases a <;> cases b <;> simp only [PBCatcher.litCode, Sat.PB.Literal.pos.injEq, Sat.PB.Literal.neg.injEq] at h ⊢ <;> omega

theorem resolveF_rel {nf : FConstr} {fdb : Std.HashMap Nat FConstr}
    {db : Std.HashMap Nat Constr} (hrel : DBRel fdb db) (hints : List PBCatcher.RupHint) :
    (resolveF nf fdb hints).map (·.map fromFConstr) =
      resolveHints (fromFConstr nf) db hints := by
  induction hints with
  | nil => rfl
  | cons h hs ih =>
    simp only [resolveF, resolveHints]
    rw [← ih]
    cases h with
    | negC => cases resolveF nf fdb hs <;> simp [resolveHint]
    | id n =>
      simp only [resolveHint]
      rw [← hrel n]
      cases fdb[n]? <;> cases resolveF nf fdb hs <;> simp

theorem resolveF_wf {nf : FConstr} {fdb : Std.HashMap Nat FConstr} (hnf : FWF nf)
    (hdb : DBWF fdb) : ∀ (hints : List PBCatcher.RupHint) (l : List FConstr),
    resolveF nf fdb hints = some l → ∀ c ∈ l, FWF c := by
  intro hints
  induction hints with
  | nil => intro l h; simp [resolveF] at h; subst h; simp
  | cons h hs ih =>
    intro l hl
    simp only [resolveF] at hl
    split at hl
    · rename_i c cs hc hcs
      simp only [Option.some.injEq] at hl
      subst hl
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases h with
        | negC => simp at hc; subst hc; exact hnf
        | id n => exact hdb n x hc
      · exact ih cs hcs x hx
    · simp at hl

/-! ### Variable bound -/

theorem varBoundF_eq (hs : Array FConstr) (hwf : ∀ c ∈ hs.toList, FWF c) :
    varBoundF hs = varBound (hs.toList.map fromFConstr) := by
  simp only [varBoundF, ← Array.forIn_toList, varBound]
  simp only [ite_pure_yield, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  simp only [List.foldl_map]
  generalize 0 = m0
  generalize hs.toList = L at hwf ⊢
  induction L generalizing m0 with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => hwf x (List.mem_cons_of_mem _ hx))]
    congr 1
    have hc := hwf c (List.mem_cons_self ..)
    rw [fromFConstr_terms, List.foldl_map, Array.toList_eq_range'_map, List.foldl_map, ← hc]
    congr 1
    funext m i
    simp only [termAt, decLit_var]
    split <;> omega

/-! ### Assignments -/

/-- Byte encoding of a variable value (`0` unassigned, `1` true, `2` false). -/
def enc : Option Bool → UInt8
  | none => 0
  | some true => 1
  | some false => 2

/-- The byte assignment represents the partial assignment. -/
def AsgnRel (asgn : ByteArray) (a : PAsgn) : Prop :=
  asgn.size = a.size ∧ ∀ v, asgnGet asgn v = enc (a.get v)

theorem asgnGet_eq (b : ByteArray) (v : Nat) : asgnGet b v = (b.data[v]?).getD 0 := by
  unfold asgnGet
  split
  · rename_i h
    have h' : v < b.data.size := h
    rw [Array.getElem?_eq_getElem h']
    rfl
  · rename_i h
    have h' : ¬ v < b.data.size := h
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt h')]
    rfl

theorem PAsgn.get_eq (a : PAsgn) (v : Nat) : a.get v = (a[v]?).getD none := rfl

theorem litValP_decLit (a : PAsgn) (l : Nat) :
    litValP a (decLit l) = if l % 2 = 0 then a.get (l / 2) else (a.get (l / 2)).map (!·) := by
  simp only [decLit, PBCatcher.litOfCode]
  split <;> rename_i h <;> simp at h <;> simp [litValP, h]

theorem mod2_toUInt8 (l : Nat) :
    (l % 2).toUInt8 = if l % 2 = 0 then 0 else 1 := by
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h]

theorem rel_false {g : Nat → UInt8} {a : PAsgn} (h : ∀ v, g v = enc (a.get v)) (l : Nat) :
    (g (l / 2) == 2 - (l % 2).toUInt8) = decide (litValP a (decLit l) = some false) := by
  rw [h, litValP_decLit, mod2_toUInt8]
  rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;>
    simp only [hl] <;> cases a.get (l / 2) with
    | none => decide
    | some b => cases b <;> decide

theorem rel_zero {g : Nat → UInt8} {a : PAsgn} (h : ∀ v, g v = enc (a.get v)) (l : Nat) :
    (g (l / 2) == 0) = decide (litValP a (decLit l) = none) := by
  rw [h, litValP_decLit]
  rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;>
    simp only [hl] <;> cases a.get (l / 2) with
    | none => decide
    | some b => cases b <;> decide

theorem rel_ne_false {g : Nat → UInt8} {a : PAsgn} (h : ∀ v, g v = enc (a.get v)) (l : Nat) :
    (g (l / 2) != 2 - (l % 2).toUInt8) = !decide (litValP a (decLit l) = some false) := by
  rw [← rel_false h l]
  rfl

theorem setLit_get (a : PAsgn) (l : Sat.PB.Literal) (w : Nat) :
    (a.setLit l).get w =
      if l.var = w ∧ l.var < a.size then some (litPol l) else a.get w := by
  simp only [PAsgn.setLit, PAsgn.get_eq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : l.var = w
  · subst h1
    by_cases h2 : l.var < a.size <;> simp [h2]
  · simp [h1]

theorem setLit_size (a : PAsgn) (l : Sat.PB.Literal) : (a.setLit l).size = a.size := by
  simp [PAsgn.setLit]

theorem rel_set {asgn : ByteArray} {a : PAsgn} (h : AsgnRel asgn a) (l : Nat) :
    AsgnRel (if l / 2 < asgn.size then asgn.set! (l / 2) ((l % 2).toUInt8 + 1) else asgn)
      (a.setLit (decLit l)) := by
  refine ⟨?_, ?_⟩
  · rw [setLit_size, ← h.1]
    split
    · show (asgn.data.setIfInBounds _ _).size = asgn.data.size
      rw [Array.size_setIfInBounds]
    · rfl
  · intro w
    rw [setLit_get, decLit_var]
    split
    · rename_i hv
      rw [asgnGet_eq]
      simp only [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      have hv' : l / 2 < asgn.data.size := hv
      by_cases hw : l / 2 = w
      · simp only [hw, ite_true]
        subst hw
        simp only [hv', ite_true, Option.getD_some, h.1 ▸ hv, and_self]
        simp only [decLit, PBCatcher.litOfCode, mod2_toUInt8]
        rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> simp [hl, litPol, enc]
      · simp only [hw, ite_false, false_and]
        rw [← asgnGet_eq, h.2]
    · rename_i hv
      have : ¬ (l / 2 = w ∧ l / 2 < a.size) := by rw [← h.1]; omega
      simp only [this, ite_false]
      exact h.2 w

/-! ### Unit propagation -/

/-- Step of pass 1 of `rupConflictF` and `rupConflictH` (as elaborated), for
the value function `g` of the assignment. -/
abbrev p1Step (c : FConstr) (g : Nat → UInt8) : Nat × Nat → Nat → Nat × Nat :=
  fun r_1 i =>
    if (g (c.lits[i]! / 2) != 2 - (c.lits[i]! % 2).toUInt8) = true then
      if (g (c.lits[i]! / 2) == 0 && decide (c.coeffs[i]! > r_1.snd)) = true then
        ⟨r_1.fst + c.coeffs[i]!, c.coeffs[i]!⟩
      else ⟨r_1.fst + c.coeffs[i]!, r_1.snd⟩
    else ⟨r_1.fst, r_1.snd⟩

theorem p1Step_eq (c : FConstr) {g : Nat → UInt8} {a : PAsgn} (h : ∀ v, g v = enc (a.get v))
    (r : Nat × Nat) (i : Nat) :
    p1Step c g r i =
      if litValP a (decLit c.lits[i]!) = some false then ⟨r.fst, r.snd⟩
      else if litValP a (decLit c.lits[i]!) = none ∧ c.coeffs[i]! > r.snd then
        ⟨r.fst + c.coeffs[i]!, c.coeffs[i]!⟩
      else ⟨r.fst + c.coeffs[i]!, r.snd⟩ := by
  simp only [p1Step, rel_ne_false h, rel_zero h]
  by_cases hf : litValP a (decLit c.lits[i]!) = some false
  · simp [hf]
  · by_cases hn : litValP a (decLit c.lits[i]!) = none <;> simp [hf, hn]

theorem pass1_spec (c : FConstr) {g : Nat → UInt8} {a : PAsgn} (h : ∀ v, g v = enc (a.get v))
    (L : List Nat) (act0 m0 : Nat) :
    (L.foldl (p1Step c g) ⟨act0, m0⟩).fst = act0 + activeSum a (L.map (termAt c)) ∧
    ∀ s, s < (L.foldl (p1Step c g) ⟨act0, m0⟩).snd ↔
      (s < m0 ∨ forcedLits a s (L.map (termAt c)) ≠ []) := by
  induction L generalizing act0 m0 with
  | nil => simp [activeSum, forcedLits]
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons, activeSum, forcedLits]
    rw [p1Step_eq c h]
    simp only [termAt]
    by_cases hf : litValP a (decLit c.lits[i]!) = some false
    · simp only [hf, ite_true, reduceCtorEq, and_false, ite_false]
      have := ih act0 m0
      exact ⟨by rw [this.1]; omega, this.2⟩
    · simp only [hf, ite_false]
      by_cases hn : litValP a (decLit c.lits[i]!) = none
      · by_cases hm : c.coeffs[i]! > m0
        · simp only [hn, hm, and_self, ite_true, and_true]
          have := ih (act0 + c.coeffs[i]!) c.coeffs[i]!
          refine ⟨by rw [this.1]; omega, fun s => ?_⟩
          rw [this.2 s]
          by_cases hs : s < c.coeffs[i]!
          · simp [hs]
          · simp only [hs, false_or, ite_false]
            constructor
            · intro h'; exact Or.inr h'
            · intro h'; rcases h' with h' | h'
              · omega
              · exact h'
        · simp only [hn, hm, and_false, ite_false]
          have := ih (act0 + c.coeffs[i]!) m0
          refine ⟨by rw [this.1]; omega, fun s => ?_⟩
          rw [this.2 s]
          by_cases hs : s < c.coeffs[i]!
          · simp only [hs]
            constructor
            · intro h'; rcases h' with h' | _
              · exact Or.inl h'
              · exact Or.inr (by simp)
            · intro h'; rcases h' with h' | _
              · exact Or.inl h'
              · exact Or.inl (by omega)
          · simp only [hs, ite_false, false_and]
      · simp only [hn, false_and, ite_false, and_false]
        have := ih (act0 + c.coeffs[i]!) m0
        exact ⟨by rw [this.1]; omega, this.2⟩

/-- Loop state of pass 2 of `rupConflictF`. -/
abbrev P2State := Option Bool × ByteArray × List Nat

/-- Body of pass 2 of `rupConflictF` (as elaborated). -/
abbrev p2Body (c : FConstr) (slack : Nat) : Nat → P2State → Id (ForInStep P2State) :=
  fun i r =>
    if c.coeffs[i]! > slack then
      if (asgnGet r.snd.fst (c.lits[i]! / 2) == 0) = true then
        pure (ForInStep.yield
          (if c.lits[i]! / 2 < r.snd.fst.size then
            ⟨none, r.snd.fst.set! (c.lits[i]! / 2) ((c.lits[i]! % 2).toUInt8 + 3),
              c.lits[i]! / 2 :: r.snd.snd⟩
          else ⟨none, r.snd.fst, r.snd.snd⟩))
      else if (asgnGet r.snd.fst (c.lits[i]! / 2) == 4 - (c.lits[i]! % 2).toUInt8) = true then
        pure (ForInStep.done ⟨some true, r.snd.fst, r.snd.snd⟩)
      else pure (ForInStep.yield ⟨none, r.snd.fst, r.snd.snd⟩)
    else pure (ForInStep.yield ⟨none, r.snd.fst, r.snd.snd⟩)

/-- Invariant of pass 2: `a0` is the assignment at the start of the
constraint, `a` the current one, `sv` the variables set so far; the byte
array represents `a` with the variables of `sv` marked (`+ 2`). -/
def P2Inv (a0 a : PAsgn) (asgn : ByteArray) (sv : List Nat) : Prop :=
  asgn.size = a.size ∧ sv.Nodup ∧
    (∀ v, asgnGet asgn v = enc (a.get v) + (if v ∈ sv then 2 else 0)) ∧
    (∀ v, a0.get v ≠ none → a.get v = a0.get v) ∧
    (∀ v, v ∈ sv ↔ (a.get v ≠ none ∧ a0.get v = none))

theorem litValP_none_iff (a : PAsgn) (l : Nat) :
    litValP a (decLit l) = none ↔ a.get (l / 2) = none := by
  rw [litValP_decLit]
  split <;> simp

theorem asgnGet_set (asgn : ByteArray) (v w : Nat) (b : UInt8) :
    asgnGet (asgn.set! v b) w = if v = w ∧ v < asgn.size then b else asgnGet asgn w := by
  rw [asgnGet_eq, asgnGet_eq]
  simp only [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : v = w
  · subst h1
    by_cases h2 : v < asgn.data.size
    · have h2' : v < asgn.size := h2
      simp [h2']
    · have h2' : ¬ v < asgn.size := h2
      simp only [h2, h2', ite_true, ite_false, and_false]
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt h2)]
  · simp [h1]

theorem size_set (asgn : ByteArray) (v : Nat) (b : UInt8) :
    (asgn.set! v b).size = asgn.size := by
  show (asgn.data.setIfInBounds _ _).size = asgn.data.size
  rw [Array.size_setIfInBounds]

theorem PAsgn.lt_of_get_ne_none {a : PAsgn} {v : Nat} (h : a.get v ≠ none) : v < a.size := by
  apply Classical.byContradiction
  intro hv
  apply h
  rw [PAsgn.get_eq, Array.getElem?_eq_none (Nat.le_of_not_lt hv)]
  rfl

theorem mark_zero {a0 a : PAsgn} {g : Nat → UInt8} {sv : List Nat}
    (hg : ∀ v, g v = enc (a.get v) + (if v ∈ sv then 2 else 0))
    (hsv : ∀ v, v ∈ sv ↔ (a.get v ≠ none ∧ a0.get v = none))
    (l : Nat) : (g (l / 2) == 0) = decide (litValP a (decLit l) = none) := by
  rw [hg, litValP_decLit]
  by_cases hm : l / 2 ∈ sv
  · have hne := ((hsv _).1 hm).1
    simp only [hm, ite_true]
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> simp only [hl] <;>
      cases h : a.get (l / 2) with
      | none => exact absurd h hne
      | some b => cases b <;> decide
  · simp only [hm, ite_false]
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> simp only [hl] <;>
      cases a.get (l / 2) with
      | none => decide
      | some b => cases b <;> decide

theorem mark_false {a0 a : PAsgn} {g : Nat → UInt8} {sv : List Nat}
    (hg : ∀ v, g v = enc (a.get v) + (if v ∈ sv then 2 else 0))
    (hsv : ∀ v, v ∈ sv ↔ (a.get v ≠ none ∧ a0.get v = none))
    (l : Nat) : (g (l / 2) == 4 - (l % 2).toUInt8) =
      decide (litValP a (decLit l) = some false ∧ l / 2 ∈ sv) := by
  rw [hg, litValP_decLit, mod2_toUInt8]
  by_cases hm : l / 2 ∈ sv
  · have hne := ((hsv _).1 hm).1
    simp only [hm, ite_true, and_true]
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> simp only [hl] <;>
      cases h : a.get (l / 2) with
      | none => exact absurd h hne
      | some b => cases b <;> decide
  · simp only [hm, ite_false, and_false]
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> simp only [hl] <;>
      cases a.get (l / 2) with
      | none => decide
      | some b => cases b <;> decide

theorem p2_zero {a0 a : PAsgn} {asgn : ByteArray} {sv : List Nat} (hI : P2Inv a0 a asgn sv)
    (l : Nat) : (asgnGet asgn (l / 2) == 0) = decide (litValP a (decLit l) = none) :=
  mark_zero hI.2.2.1 hI.2.2.2.2 l

theorem p2_false {a0 a : PAsgn} {asgn : ByteArray} {sv : List Nat} (hI : P2Inv a0 a asgn sv)
    (l : Nat) : (asgnGet asgn (l / 2) == 4 - (l % 2).toUInt8) =
      decide (litValP a (decLit l) = some false ∧ l / 2 ∈ sv) :=
  mark_false hI.2.2.1 hI.2.2.2.2 l

theorem mark_val (l : Nat) :
    (l % 2).toUInt8 + 3 = enc (some (litPol (decLit l))) + 2 := by
  simp only [decLit, PBCatcher.litOfCode, mod2_toUInt8]
  rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> simp [hl, litPol, enc] <;> decide

theorem p2Inv_set {a0 a : PAsgn} {asgn : ByteArray} {sv : List Nat}
    (hI : P2Inv a0 a asgn sv) (l : Nat) (hn : a.get (l / 2) = none) (hv : l / 2 < asgn.size) :
    P2Inv a0 (a.setLit (decLit l)) (asgn.set! (l / 2) ((l % 2).toUInt8 + 3)) (l / 2 :: sv) := by
  have hnm : l / 2 ∉ sv := fun hm => ((hI.2.2.2.2 _).1 hm).1 hn
  have h0 : a0.get (l / 2) = none := by
    apply Classical.byContradiction
    intro h'
    exact h' ((hI.2.2.2.1 _ h') ▸ hn)
  have hva : l / 2 < a.size := hI.1 ▸ hv
  refine ⟨?_, List.nodup_cons.2 ⟨hnm, hI.2.1⟩, ?_, ?_, ?_⟩
  · rw [size_set, setLit_size, hI.1]
  · intro w
    rw [asgnGet_set, setLit_get, decLit_var]
    by_cases hw : l / 2 = w
    · subst hw
      simp only [hv, hva, and_self, ite_true, List.mem_cons_self]
      exact mark_val l
    · simp only [hw, false_and, ite_false, List.mem_cons, Ne.symm hw, false_or]
      exact hI.2.2.1 w
  · intro w hw
    rw [setLit_get, decLit_var]
    have : l / 2 ≠ w := by intro he; subst he; exact hw h0
    simp only [this, false_and, ite_false]
    exact hI.2.2.2.1 w hw
  · intro w
    rw [setLit_get, decLit_var]
    by_cases hw : l / 2 = w
    · subst hw
      simp [hva, h0]
    · simp only [hw, false_and, ite_false, List.mem_cons, Ne.symm hw, false_or]
      exact hI.2.2.2.2 w

theorem p2Inv_set_out {a0 a : PAsgn} {asgn : ByteArray} {sv : List Nat}
    (hI : P2Inv a0 a asgn sv) (l : Nat) (hv : ¬ l / 2 < asgn.size) :
    P2Inv a0 (a.setLit (decLit l)) asgn sv := by
  have hg : ∀ w, (a.setLit (decLit l)).get w = a.get w := by
    intro w
    rw [setLit_get, decLit_var]
    have : ¬ (l / 2 = w ∧ l / 2 < a.size) := by rw [← hI.1]; omega
    simp only [this, ite_false]
  refine ⟨by rw [setLit_size]; exact hI.1, hI.2.1, ?_, ?_, ?_⟩
  · intro w; rw [hg]; exact hI.2.2.1 w
  · intro w hw; rw [hg]; exact hI.2.2.2.1 w hw
  · intro w; rw [hg]; exact hI.2.2.2.2 w

theorem p2Body_eq {c : FConstr} {slack : Nat} {a0 a : PAsgn} {asgn : ByteArray}
    {sv : List Nat} (hI : P2Inv a0 a asgn sv) (i : Nat) :
    p2Body c slack i ⟨none, asgn, sv⟩ =
      if slack < c.coeffs[i]! then
        if litValP a (decLit c.lits[i]!) = none then
          pure (ForInStep.yield
            (if c.lits[i]! / 2 < asgn.size then
              ⟨none, asgn.set! (c.lits[i]! / 2) ((c.lits[i]! % 2).toUInt8 + 3),
                c.lits[i]! / 2 :: sv⟩
            else ⟨none, asgn, sv⟩))
        else if litValP a (decLit c.lits[i]!) = some false ∧ c.lits[i]! / 2 ∈ sv then
          pure (ForInStep.done ⟨some true, asgn, sv⟩)
        else pure (ForInStep.yield ⟨none, asgn, sv⟩)
      else pure (ForInStep.yield ⟨none, asgn, sv⟩) := by
  simp only [p2Body]
  rw [p2_zero hI, p2_false hI]
  by_cases hs : slack < c.coeffs[i]!
  · simp only [gt_iff_lt, hs, ite_true]
    by_cases hn : litValP a (decLit c.lits[i]!) = none
    · simp only [hn, decide_true, ite_true]
    · simp only [hn, decide_false, Bool.false_eq_true, ite_false]
      by_cases hm : c.lits[i]! / 2 ∈ sv <;>
      by_cases hf : litValP a (decLit c.lits[i]!) = some false <;> simp [hm, hf]
  · simp only [gt_iff_lt, hs, ite_false]

theorem pass2_spec (c : FConstr) (slack : Nat) (a0 : PAsgn) :
    ∀ (L : List Nat) (a : PAsgn) (asgn : ByteArray) (sv : List Nat), P2Inv a0 a asgn sv →
    match assignLits a (forcedLits a0 slack (L.map (termAt c))) with
    | none => (Id.run (forIn L (⟨none, asgn, sv⟩ : P2State) (p2Body c slack))).fst = some true
    | some a' => (Id.run (forIn L (⟨none, asgn, sv⟩ : P2State) (p2Body c slack))).fst = none ∧
        P2Inv a0 a' (Id.run (forIn L (⟨none, asgn, sv⟩ : P2State) (p2Body c slack))).snd.fst
          (Id.run (forIn L (⟨none, asgn, sv⟩ : P2State) (p2Body c slack))).snd.snd := by
  intro L
  induction L with
  | nil =>
    intro a asgn sv hI
    simp only [List.map_nil, forcedLits, assignLits, List.forIn_nil]
    exact ⟨rfl, hI⟩
  | cons i is ih =>
    intro a asgn sv hI
    simp only [List.map_cons, termAt, forcedLits, List.forIn_cons, Id.run_bind]
    rw [p2Body_eq hI]
    by_cases hs : slack < c.coeffs[i]!
    · by_cases hn : litValP a (decLit c.lits[i]!) = none
      · have hn' : a.get (c.lits[i]! / 2) = none := (litValP_none_iff _ _).1 hn
        have h0 : a0.get (c.lits[i]! / 2) = none := by
          apply Classical.byContradiction
          intro h'
          exact h' (hI.2.2.2.1 _ h' ▸ hn')
        have h0' : litValP a0 (decLit c.lits[i]!) = none := (litValP_none_iff _ _).2 h0
        simp only [hs, hn, h0', and_self, ite_true, assignLits]
        by_cases hv : c.lits[i]! / 2 < asgn.size
        · simp only [hv, ite_true, Id.run_pure]
          exact ih _ _ _ (p2Inv_set hI _ hn' hv)
        · simp only [hv, ite_false, Id.run_pure]
          exact ih _ _ _ (p2Inv_set_out hI _ hv)
      · have hget : a.get (c.lits[i]! / 2) ≠ none := by rwa [litValP_none_iff] at hn
        by_cases h0 : litValP a0 (decLit c.lits[i]!) = none
        · have hmem : c.lits[i]! / 2 ∈ sv :=
            (hI.2.2.2.2 _).2 ⟨hget, (litValP_none_iff _ _).1 h0⟩
          simp only [hs, h0, hn, hmem, and_self, and_true, ite_true, ite_false, assignLits]
          cases hv : litValP a (decLit c.lits[i]!) with
          | none => exact absurd hv hn
          | some b =>
            cases b with
            | false => simp
            | true =>
              exact ih a asgn sv hI
        · have hmem : c.lits[i]! / 2 ∉ sv := by
            intro hm
            exact h0 ((litValP_none_iff _ _).2 ((hI.2.2.2.2 _).1 hm).2)
          simp only [hs, h0, hn, hmem, and_false, ite_true, ite_false, Id.run_pure]
          exact ih a asgn sv hI
    · simp only [hs, false_and, ite_false, Id.run_pure]
      exact ih a asgn sv hI

/-- Removing the marks of pass 2 gives the represented assignment. -/
theorem unmarkVars_rel : ∀ (sv : List Nat) (asgn : ByteArray) (a : PAsgn),
    asgn.size = a.size → sv.Nodup → (∀ v ∈ sv, v < asgn.size) →
    (∀ v, asgnGet asgn v = enc (a.get v) + (if v ∈ sv then 2 else 0)) →
    AsgnRel (unmarkVars asgn sv) a
  | [], asgn, a, hs, _, _, hv => ⟨hs, fun v => by rw [unmarkVars, hv v]; simp⟩
  | v :: vs, asgn, a, hs, hnd, hin, hv => by
    rw [unmarkVars]
    have hvi : v < asgn.size := hin v (List.mem_cons_self ..)
    have hnv : v ∉ vs := (List.nodup_cons.1 hnd).1
    apply unmarkVars_rel vs
    · rw [size_set, hs]
    · exact (List.nodup_cons.1 hnd).2
    · intro w hw
      rw [size_set]
      exact hin w (List.mem_cons_of_mem _ hw)
    · intro w
      rw [asgnGet_set]
      by_cases hw : v = w
      · subst hw
        simp only [hvi, and_self, ite_true, hnv, ite_false]
        rw [hv v]
        simp
      · simp only [hw, false_and, ite_false]
        rw [hv w]
        simp [List.mem_cons, Ne.symm hw]

theorem unmarkVars_of_inv {a0 a : PAsgn} {asgn : ByteArray} {sv : List Nat}
    (hI : P2Inv a0 a asgn sv) : AsgnRel (unmarkVars asgn sv) a :=
  unmarkVars_rel sv asgn a hI.1 hI.2.1
    (fun v hv => hI.1 ▸ PAsgn.lt_of_get_ne_none ((hI.2.2.2.2 v).1 hv).1) hI.2.2.1

theorem zeroBytes_data (n : Nat) : (zeroBytes n).data = Array.replicate n 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [zeroBytes]
    split
    · rename_i h; subst h; rfl
    · rename_i h
      have ih' := ih (n / 2) (by omega)
      split
      · rw [ByteArray.data_append, ih', Array.replicate_append_replicate]
        congr 1; omega
      · rw [ByteArray.data_push, ByteArray.data_append, ih', Array.replicate_append_replicate,
          ← Array.replicate_succ]
        congr 1; omega

theorem init_rel (n : Nat) : AsgnRel (zeroBytes n) (Array.replicate n none) := by
  have hd := zeroBytes_data n
  refine ⟨?_, ?_⟩
  · rw [← ByteArray.size_data, hd]; simp
  · intro v
    rw [asgnGet_eq, hd, PAsgn.get_eq]
    simp only [Array.getElem?_replicate]
    split <;> rfl

theorem propagateRound_isNone_ch (a : PAsgn) (ch ch' : Bool) (L : List Constr) :
    (propagateRound a ch L).isNone = (propagateRound a ch' L).isNone := by
  induction L generalizing a ch ch' with
  | nil => rfl
  | cons c cs ih =>
    simp only [propagateRound]
    split
    · rfl
    · exact ih _ _ _
    · split
      · rfl
      · exact ih _ _ _

theorem rupConflictF_eq (hs : Array FConstr) (n : Nat) (hwf : ∀ c ∈ hs.toList, FWF c) :
    rupConflictF hs n =
      (propagateRound (Array.replicate n none) false (hs.toList.map fromFConstr)).isNone := by
  simp only [rupConflictF, ← Array.forIn_toList, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, ite_pure_yield, pure_bind, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, List.forIn_pure_yield_eq_foldl]
  have hR := init_rel n
  generalize zeroBytes n = asgn0 at hR ⊢
  generalize Array.replicate n none = a0 at hR ⊢
  generalize hs.toList = L at hwf ⊢
  simp only [Id.run_bind]
  induction L generalizing asgn0 a0 with
  | nil => simp [propagateRound]
  | cons c cs ih =>
    have hc : FWF c := hwf c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, FWF x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    simp only [List.forIn_cons, Id.run_bind, List.map_cons, propagateRound, propagateConstr,
      fromFConstr_terms, fromFConstr_degree]
    have h1 := pass1_spec c hR.2 (List.range' 0 c.lits.size) 0 0
    generalize List.foldl (p1Step c (asgnGet asgn0)) ⟨0, 0⟩ (List.range' 0 c.lits.size) = p
      at h1 ⊢
    have hc' : c.coeffs.size = c.lits.size := hc
    rw [hc']
    generalize hT : List.map (termAt c) (List.range' 0 c.lits.size) = T at h1 ⊢
    have hpf : p.fst = activeSum a0 T := by rw [h1.1]; omega
    rw [hpf]
    by_cases hlt : activeSum a0 T < c.degree
    · simp [hlt]
    · simp only [hlt, ite_false]
      generalize activeSum a0 T - c.degree = s at h1 ⊢
      by_cases hgt : p.snd > s
      · have hne : forcedLits a0 s T ≠ [] := by
          rcases (h1.2 s).1 hgt with h | h
          · omega
          · exact h
        have h2 := pass2_spec c s a0 (List.range' 0 c.lits.size) a0 asgn0 []
          ⟨hR.1, List.nodup_nil, fun v => by rw [hR.2 v]; simp, fun _ _ => rfl,
            fun v => ⟨fun h => by simp at h, fun h => absurd h.2 h.1⟩⟩
        rw [hT] at h2
        generalize forIn (List.range' 0 c.lits.size) (⟨none, asgn0, []⟩ : P2State)
          (p2Body c s) = q at h2 ⊢
        simp only [hgt, ite_true]
        cases hfl : forcedLits a0 s T with
        | nil => exact absurd hfl hne
        | cons l ls =>
          rw [hfl] at h2
          cases hal : assignLits a0 (l :: ls) with
          | none =>
            rw [hal] at h2
            simp [h2]
          | some a' =>
            rw [hal] at h2
            simp only [Id.run_bind, h2.1, Id.run_pure]
            rw [propagateRound_isNone_ch a' true false]
            exact ih _ _ (unmarkVars_of_inv h2.2) hcs
      · have hfl : forcedLits a0 s T = [] := by
          apply Classical.byContradiction
          intro h
          exact hgt ((h1.2 s).2 (Or.inr h))
        simp only [hgt, ite_false, hfl, Id.run_pure]
        exact ih _ _ hR hcs

/-! ### Hash-map assignment (`rupConflictH`) -/

theorem hGet_insert (m : Std.HashMap Nat UInt8) (v w : Nat) (b : UInt8) :
    hGet (m.insert v b) w = if v = w then b else hGet m w := by
  simp only [hGet, Std.HashMap.getD_insert]
  by_cases h : v = w <;> simp [h]

theorem hGet_empty (w : Nat) : hGet ({} : Std.HashMap Nat UInt8) w = 0 := by
  simp [hGet]

/-- Loop state of pass 2 of `rupConflictH`. -/
abbrev P2StateH := Option Bool × Std.HashMap Nat UInt8 × List Nat

/-- Body of pass 2 of `rupConflictH` (as elaborated). -/
abbrev p2BodyH (c : FConstr) (n slack : Nat) : Nat → P2StateH → Id (ForInStep P2StateH) :=
  fun i r =>
    if c.coeffs[i]! > slack then
      if (hGet r.snd.fst (c.lits[i]! / 2) == 0) = true then
        pure (ForInStep.yield
          (if c.lits[i]! / 2 < n then
            ⟨none, r.snd.fst.insert (c.lits[i]! / 2) ((c.lits[i]! % 2).toUInt8 + 3),
              c.lits[i]! / 2 :: r.snd.snd⟩
          else ⟨none, r.snd.fst, r.snd.snd⟩))
      else if (hGet r.snd.fst (c.lits[i]! / 2) == 4 - (c.lits[i]! % 2).toUInt8) = true then
        pure (ForInStep.done ⟨some true, r.snd.fst, r.snd.snd⟩)
      else pure (ForInStep.yield ⟨none, r.snd.fst, r.snd.snd⟩)
    else pure (ForInStep.yield ⟨none, r.snd.fst, r.snd.snd⟩)

/-- Invariant of pass 2 of `rupConflictH` (as `P2Inv`, with the size `n`). -/
def P2InvH (n : Nat) (a0 a : PAsgn) (m : Std.HashMap Nat UInt8) (sv : List Nat) : Prop :=
  a.size = n ∧ sv.Nodup ∧
    (∀ v, hGet m v = enc (a.get v) + (if v ∈ sv then 2 else 0)) ∧
    (∀ v, a0.get v ≠ none → a.get v = a0.get v) ∧
    (∀ v, v ∈ sv ↔ (a.get v ≠ none ∧ a0.get v = none))

theorem p2InvH_set {n : Nat} {a0 a : PAsgn} {m : Std.HashMap Nat UInt8} {sv : List Nat}
    (hI : P2InvH n a0 a m sv) (l : Nat) (hn : a.get (l / 2) = none) (hv : l / 2 < n) :
    P2InvH n a0 (a.setLit (decLit l)) (m.insert (l / 2) ((l % 2).toUInt8 + 3))
      (l / 2 :: sv) := by
  have hnm : l / 2 ∉ sv := fun hm => ((hI.2.2.2.2 _).1 hm).1 hn
  have h0 : a0.get (l / 2) = none := by
    apply Classical.byContradiction
    intro h'
    exact h' ((hI.2.2.2.1 _ h') ▸ hn)
  have hva : l / 2 < a.size := hI.1 ▸ hv
  refine ⟨?_, List.nodup_cons.2 ⟨hnm, hI.2.1⟩, ?_, ?_, ?_⟩
  · rw [setLit_size, hI.1]
  · intro w
    rw [hGet_insert, setLit_get, decLit_var]
    by_cases hw : l / 2 = w
    · subst hw
      simp only [hva, and_self, ite_true, List.mem_cons_self]
      exact mark_val l
    · simp only [hw, false_and, ite_false, List.mem_cons, Ne.symm hw, false_or]
      exact hI.2.2.1 w
  · intro w hw
    rw [setLit_get, decLit_var]
    have : l / 2 ≠ w := by intro he; subst he; exact hw h0
    simp only [this, false_and, ite_false]
    exact hI.2.2.2.1 w hw
  · intro w
    rw [setLit_get, decLit_var]
    by_cases hw : l / 2 = w
    · subst hw
      simp [hva, h0]
    · simp only [hw, false_and, ite_false, List.mem_cons, Ne.symm hw, false_or]
      exact hI.2.2.2.2 w

theorem p2InvH_set_out {n : Nat} {a0 a : PAsgn} {m : Std.HashMap Nat UInt8} {sv : List Nat}
    (hI : P2InvH n a0 a m sv) (l : Nat) (hv : ¬ l / 2 < n) :
    P2InvH n a0 (a.setLit (decLit l)) m sv := by
  have hg : ∀ w, (a.setLit (decLit l)).get w = a.get w := by
    intro w
    rw [setLit_get, decLit_var]
    have : ¬ (l / 2 = w ∧ l / 2 < a.size) := by rw [hI.1]; omega
    simp only [this, ite_false]
  refine ⟨by rw [setLit_size]; exact hI.1, hI.2.1, ?_, ?_, ?_⟩
  · intro w; rw [hg]; exact hI.2.2.1 w
  · intro w hw; rw [hg]; exact hI.2.2.2.1 w hw
  · intro w; rw [hg]; exact hI.2.2.2.2 w

theorem p2BodyH_eq {c : FConstr} {n slack : Nat} {a0 a : PAsgn} {m : Std.HashMap Nat UInt8}
    {sv : List Nat} (hI : P2InvH n a0 a m sv) (i : Nat) :
    p2BodyH c n slack i ⟨none, m, sv⟩ =
      if slack < c.coeffs[i]! then
        if litValP a (decLit c.lits[i]!) = none then
          pure (ForInStep.yield
            (if c.lits[i]! / 2 < n then
              ⟨none, m.insert (c.lits[i]! / 2) ((c.lits[i]! % 2).toUInt8 + 3),
                c.lits[i]! / 2 :: sv⟩
            else ⟨none, m, sv⟩))
        else if litValP a (decLit c.lits[i]!) = some false ∧ c.lits[i]! / 2 ∈ sv then
          pure (ForInStep.done ⟨some true, m, sv⟩)
        else pure (ForInStep.yield ⟨none, m, sv⟩)
      else pure (ForInStep.yield ⟨none, m, sv⟩) := by
  simp only [p2BodyH]
  rw [mark_zero hI.2.2.1 hI.2.2.2.2, mark_false hI.2.2.1 hI.2.2.2.2]
  by_cases hs : slack < c.coeffs[i]!
  · simp only [gt_iff_lt, hs, ite_true]
    by_cases hn : litValP a (decLit c.lits[i]!) = none
    · simp only [hn, decide_true, ite_true]
    · simp only [hn, decide_false, Bool.false_eq_true, ite_false]
      by_cases hm : c.lits[i]! / 2 ∈ sv <;>
      by_cases hf : litValP a (decLit c.lits[i]!) = some false <;> simp [hm, hf]
  · simp only [gt_iff_lt, hs, ite_false]

theorem pass2H_spec (c : FConstr) (n slack : Nat) (a0 : PAsgn) :
    ∀ (L : List Nat) (a : PAsgn) (m : Std.HashMap Nat UInt8) (sv : List Nat),
    P2InvH n a0 a m sv →
    match assignLits a (forcedLits a0 slack (L.map (termAt c))) with
    | none => (Id.run (forIn L (⟨none, m, sv⟩ : P2StateH) (p2BodyH c n slack))).fst = some true
    | some a' => (Id.run (forIn L (⟨none, m, sv⟩ : P2StateH) (p2BodyH c n slack))).fst = none ∧
        P2InvH n a0 a' (Id.run (forIn L (⟨none, m, sv⟩ : P2StateH) (p2BodyH c n slack))).snd.fst
          (Id.run (forIn L (⟨none, m, sv⟩ : P2StateH) (p2BodyH c n slack))).snd.snd := by
  intro L
  induction L with
  | nil =>
    intro a m sv hI
    simp only [List.map_nil, forcedLits, assignLits, List.forIn_nil]
    exact ⟨rfl, hI⟩
  | cons i is ih =>
    intro a m sv hI
    simp only [List.map_cons, termAt, forcedLits, List.forIn_cons, Id.run_bind]
    rw [p2BodyH_eq hI]
    by_cases hs : slack < c.coeffs[i]!
    · by_cases hn : litValP a (decLit c.lits[i]!) = none
      · have hn' : a.get (c.lits[i]! / 2) = none := (litValP_none_iff _ _).1 hn
        have h0 : a0.get (c.lits[i]! / 2) = none := by
          apply Classical.byContradiction
          intro h'
          exact h' (hI.2.2.2.1 _ h' ▸ hn')
        have h0' : litValP a0 (decLit c.lits[i]!) = none := (litValP_none_iff _ _).2 h0
        simp only [hs, hn, h0', and_self, ite_true, assignLits]
        by_cases hv : c.lits[i]! / 2 < n
        · simp only [hv, ite_true, Id.run_pure]
          exact ih _ _ _ (p2InvH_set hI _ hn' hv)
        · simp only [hv, ite_false, Id.run_pure]
          exact ih _ _ _ (p2InvH_set_out hI _ hv)
      · have hget : a.get (c.lits[i]! / 2) ≠ none := by rwa [litValP_none_iff] at hn
        by_cases h0 : litValP a0 (decLit c.lits[i]!) = none
        · have hmem : c.lits[i]! / 2 ∈ sv :=
            (hI.2.2.2.2 _).2 ⟨hget, (litValP_none_iff _ _).1 h0⟩
          simp only [hs, h0, hn, hmem, and_self, and_true, ite_true, ite_false, assignLits]
          cases hv : litValP a (decLit c.lits[i]!) with
          | none => exact absurd hv hn
          | some b =>
            cases b with
            | false => simp
            | true =>
              exact ih a m sv hI
        · have hmem : c.lits[i]! / 2 ∉ sv := by
            intro hm
            exact h0 ((litValP_none_iff _ _).2 ((hI.2.2.2.2 _).1 hm).2)
          simp only [hs, h0, hn, hmem, and_false, ite_true, ite_false, Id.run_pure]
          exact ih a m sv hI
    · simp only [hs, false_and, ite_false, Id.run_pure]
      exact ih a m sv hI

/-- Removing the marks of pass 2 of `rupConflictH`. -/
theorem unmarkVarsH_rel : ∀ (sv : List Nat) (m : Std.HashMap Nat UInt8) (a : PAsgn),
    sv.Nodup → (∀ v, hGet m v = enc (a.get v) + (if v ∈ sv then 2 else 0)) →
    ∀ v, hGet (unmarkVarsH m sv) v = enc (a.get v)
  | [], m, a, _, hv => fun v => by rw [unmarkVarsH, hv v]; simp
  | v :: vs, m, a, hnd, hv => by
    rw [unmarkVarsH]
    have hnv : v ∉ vs := (List.nodup_cons.1 hnd).1
    apply unmarkVarsH_rel vs _ a (List.nodup_cons.1 hnd).2
    intro w
    rw [hGet_insert]
    by_cases hw : v = w
    · subst hw
      simp only [ite_true, hnv, ite_false]
      rw [hv v]
      simp
    · simp only [hw, ite_false]
      rw [hv w]
      simp [List.mem_cons, Ne.symm hw]

theorem rupConflictH_eq (hs : Array FConstr) (n : Nat) (hwf : ∀ c ∈ hs.toList, FWF c) :
    rupConflictH hs n =
      (propagateRound (Array.replicate n none) false (hs.toList.map fromFConstr)).isNone := by
  simp only [rupConflictH, ← Array.forIn_toList, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, ite_pure_yield, pure_bind, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, List.forIn_pure_yield_eq_foldl]
  have hR : (Array.replicate n none : PAsgn).size = n ∧
      ∀ v, hGet ({} : Std.HashMap Nat UInt8) v =
        enc (PAsgn.get (Array.replicate n none) v) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [hGet_empty, PAsgn.get_eq]
    simp only [Array.getElem?_replicate]
    split <;> rfl
  generalize ({} : Std.HashMap Nat UInt8) = m0 at hR ⊢
  generalize Array.replicate n none = a0 at hR ⊢
  generalize hs.toList = L at hwf ⊢
  simp only [Id.run_bind]
  induction L generalizing m0 a0 with
  | nil => simp [propagateRound]
  | cons c cs ih =>
    have hc : FWF c := hwf c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, FWF x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    simp only [List.forIn_cons, Id.run_bind, List.map_cons, propagateRound, propagateConstr,
      fromFConstr_terms, fromFConstr_degree]
    have h1 := pass1_spec c hR.2 (List.range' 0 c.lits.size) 0 0
    generalize List.foldl (p1Step c (hGet m0)) ⟨0, 0⟩ (List.range' 0 c.lits.size) = p
      at h1 ⊢
    have hc' : c.coeffs.size = c.lits.size := hc
    rw [hc']
    generalize hT : List.map (termAt c) (List.range' 0 c.lits.size) = T at h1 ⊢
    have hpf : p.fst = activeSum a0 T := by rw [h1.1]; omega
    rw [hpf]
    by_cases hlt : activeSum a0 T < c.degree
    · simp [hlt]
    · simp only [hlt, ite_false]
      generalize activeSum a0 T - c.degree = s at h1 ⊢
      by_cases hgt : p.snd > s
      · have hne : forcedLits a0 s T ≠ [] := by
          rcases (h1.2 s).1 hgt with h | h
          · omega
          · exact h
        have h2 := pass2H_spec c n s a0 (List.range' 0 c.lits.size) a0 m0 []
          ⟨hR.1, List.nodup_nil, fun v => by rw [hR.2 v]; simp, fun _ _ => rfl,
            fun v => ⟨fun h => by simp at h, fun h => absurd h.2 h.1⟩⟩
        rw [hT] at h2
        generalize forIn (List.range' 0 c.lits.size) (⟨none, m0, []⟩ : P2StateH)
          (p2BodyH c n s) = q at h2 ⊢
        simp only [hgt, ite_true]
        cases hfl : forcedLits a0 s T with
        | nil => exact absurd hfl hne
        | cons l ls =>
          rw [hfl] at h2
          cases hal : assignLits a0 (l :: ls) with
          | none =>
            rw [hal] at h2
            simp [h2]
          | some a' =>
            rw [hal] at h2
            simp only [Id.run_bind, h2.1, Id.run_pure]
            rw [propagateRound_isNone_ch a' true false]
            exact ih _ _ ⟨h2.2.1, unmarkVarsH_rel _ _ _ h2.2.2.1 h2.2.2.2.1⟩ hcs
      · have hfl : forcedLits a0 s T = [] := by
          apply Classical.byContradiction
          intro h
          exact hgt ((h1.2 s).2 (Or.inr h))
        simp only [hgt, ite_false, hfl, Id.run_pure]
        exact ih _ _ hR hcs

/-! ### Main theorem -/

/-- The fast RUP check computes the verified one on the decoded constraints. -/
theorem verifyFRupBool_eq (nf : FConstr) (hints : List PBCatcher.RupHint)
    (fdb : Std.HashMap Nat FConstr) (db : Std.HashMap Nat Constr) (nv : Nat)
    (hnf : FWF nf) (hdb : DBWF fdb) (hrel : DBRel fdb db) :
    verifyFRupBool nf hints fdb nv = verifyRupBool (fromFConstr nf) hints db nv := by
  simp only [verifyFRupBool, verifyRupBool]
  rw [rupFHintConstrs_eq, ← resolveF_rel hrel]
  cases h : resolveF nf fdb hints with
  | none => rfl
  | some l =>
    have hwf : ∀ c ∈ l.toArray.toList, FWF c := resolveF_wf hnf hdb hints l h
    simp only [Option.map_some]
    split
    · rw [rupConflictF_eq _ _ hwf, varBoundF_eq _ hwf]
    · rw [rupConflictH_eq _ _ hwf, varBoundF_eq _ hwf]

/-- Refinement: a RUP step accepted by the fast check is accepted by the
verified check. -/
theorem verifyFRupBool_refines (nf : FConstr) (hints : List PBCatcher.RupHint)
    (fdb : Std.HashMap Nat FConstr) (db : Std.HashMap Nat Constr) (nv : Nat)
    (hnf : FWF nf) (hdb : DBWF fdb) (hrel : DBRel fdb db) :
    verifyFRupBool nf hints fdb nv = true →
      verifyRupBool (fromFConstr nf) hints db nv = true := by
  rw [verifyFRupBool_eq nf hints fdb db nv hnf hdb hrel]
  exact id

end PBCatcher.Reflect.Fast
