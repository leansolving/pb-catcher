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
  simp only [rupFHintConstrs, pure_bind]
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

theorem rel_false {asgn : ByteArray} {a : PAsgn} (h : AsgnRel asgn a) (l : Nat) :
    (asgnGet asgn (l / 2) == 2 - (l % 2).toUInt8) = decide (litValP a (decLit l) = some false) := by
  rw [h.2, litValP_decLit, mod2_toUInt8]
  rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;>
    simp only [hl] <;> cases a.get (l / 2) with
    | none => decide
    | some b => cases b <;> decide

theorem rel_zero {asgn : ByteArray} {a : PAsgn} (h : AsgnRel asgn a) (l : Nat) :
    (asgnGet asgn (l / 2) == 0) = decide (litValP a (decLit l) = none) := by
  rw [h.2, litValP_decLit]
  rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;>
    simp only [hl] <;> cases a.get (l / 2) with
    | none => decide
    | some b => cases b <;> decide

theorem rel_ne_false {asgn : ByteArray} {a : PAsgn} (h : AsgnRel asgn a) (l : Nat) :
    (asgnGet asgn (l / 2) != 2 - (l % 2).toUInt8) = !decide (litValP a (decLit l) = some false) := by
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
      · simp only [hw, if_true]
        subst hw
        simp only [hv', if_true, Option.getD_some, h.1 ▸ hv, and_self]
        simp only [decLit, PBCatcher.litOfCode, mod2_toUInt8]
        rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> simp [hl, litPol, enc]
      · simp only [hw, if_false, false_and]
        rw [← asgnGet_eq, h.2]
    · rename_i hv
      have : ¬ (l / 2 = w ∧ l / 2 < a.size) := by rw [← h.1]; omega
      simp only [this, if_false]
      exact h.2 w

/-! ### Unit propagation -/

/-- Step of pass 1 of `rupConflictF` (as elaborated). -/
abbrev p1Step (c : FConstr) (asgn : ByteArray) : MProd Nat Nat → Nat → MProd Nat Nat :=
  fun r_1 i =>
    if (asgnGet asgn (c.lits[i]! / 2) != 2 - (c.lits[i]! % 2).toUInt8) = true then
      if (asgnGet asgn (c.lits[i]! / 2) == 0 && decide (c.coeffs[i]! > r_1.snd)) = true then
        ⟨r_1.fst + c.coeffs[i]!, c.coeffs[i]!⟩
      else ⟨r_1.fst + c.coeffs[i]!, r_1.snd⟩
    else ⟨r_1.fst, r_1.snd⟩

theorem p1Step_eq (c : FConstr) {asgn : ByteArray} {a : PAsgn} (h : AsgnRel asgn a)
    (r : MProd Nat Nat) (i : Nat) :
    p1Step c asgn r i =
      if litValP a (decLit c.lits[i]!) = some false then ⟨r.fst, r.snd⟩
      else if litValP a (decLit c.lits[i]!) = none ∧ c.coeffs[i]! > r.snd then
        ⟨r.fst + c.coeffs[i]!, c.coeffs[i]!⟩
      else ⟨r.fst + c.coeffs[i]!, r.snd⟩ := by
  simp only [p1Step, rel_ne_false h, rel_zero h]
  by_cases hf : litValP a (decLit c.lits[i]!) = some false
  · simp [hf]
  · by_cases hn : litValP a (decLit c.lits[i]!) = none <;> simp [hf, hn]

theorem pass1_spec (c : FConstr) {asgn : ByteArray} {a : PAsgn} (h : AsgnRel asgn a)
    (L : List Nat) (act0 m0 : Nat) :
    (L.foldl (p1Step c asgn) ⟨act0, m0⟩).fst = act0 + activeSum a (L.map (termAt c)) ∧
    ∀ s, s < (L.foldl (p1Step c asgn) ⟨act0, m0⟩).snd ↔
      (s < m0 ∨ forcedLits a s (L.map (termAt c)) ≠ []) := by
  induction L generalizing act0 m0 with
  | nil => simp [activeSum, forcedLits]
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons, activeSum, forcedLits]
    rw [p1Step_eq c h]
    simp only [termAt]
    by_cases hf : litValP a (decLit c.lits[i]!) = some false
    · have hn : ¬ litValP a (decLit c.lits[i]!) = none := by rw [hf]; simp
      simp only [hf, if_true, reduceCtorEq, and_false, if_false]
      have := ih act0 m0
      exact ⟨by rw [this.1]; omega, this.2⟩
    · simp only [hf, if_false]
      by_cases hn : litValP a (decLit c.lits[i]!) = none
      · by_cases hm : c.coeffs[i]! > m0
        · simp only [hn, hm, and_self, if_true, and_true]
          have := ih (act0 + c.coeffs[i]!) c.coeffs[i]!
          refine ⟨by rw [this.1]; omega, fun s => ?_⟩
          rw [this.2 s]
          by_cases hs : s < c.coeffs[i]!
          · simp [hs]
          · simp only [hs, false_or, if_false]
            constructor
            · intro h'; exact Or.inr h'
            · intro h'; rcases h' with h' | h'
              · omega
              · exact h'
        · simp only [hn, hm, and_false, if_false]
          have := ih (act0 + c.coeffs[i]!) m0
          refine ⟨by rw [this.1]; omega, fun s => ?_⟩
          rw [this.2 s]
          by_cases hs : s < c.coeffs[i]!
          · simp only [hs]
            constructor
            · intro h'; rcases h' with h' | h'
              · exact Or.inl h'
              · exact Or.inr (by simp)
            · intro h'; rcases h' with h' | h'
              · exact Or.inl h'
              · exact Or.inl (by omega)
          · simp only [hs, if_false, false_and]
      · simp only [hn, false_and, if_false, and_false]
        have := ih (act0 + c.coeffs[i]!) m0
        exact ⟨by rw [this.1]; omega, this.2⟩

/-- Loop state of pass 2 of `rupConflictF`. -/
abbrev P2State := MProd (Option Bool) (MProd ByteArray (List Nat))

/-- Body of pass 2 of `rupConflictF` (as elaborated). -/
abbrev p2Body (c : FConstr) (slack : Nat) : Nat → P2State → Id (ForInStep P2State) :=
  fun i r =>
    if c.coeffs[i]! > slack then
      if (asgnGet r.snd.fst (c.lits[i]! / 2) == 0) = true then
        pure (ForInStep.yield
          (if c.lits[i]! / 2 < r.snd.fst.size then
            ⟨none, r.snd.fst.set! (c.lits[i]! / 2) ((c.lits[i]! % 2).toUInt8 + 1),
              c.lits[i]! / 2 :: r.snd.snd⟩
          else ⟨none, r.snd.fst, c.lits[i]! / 2 :: r.snd.snd⟩))
      else if (asgnGet r.snd.fst (c.lits[i]! / 2) == 2 - (c.lits[i]! % 2).toUInt8 &&
          r.snd.snd.contains (c.lits[i]! / 2)) = true then
        pure (ForInStep.done ⟨some true, r.snd.fst, r.snd.snd⟩)
      else pure (ForInStep.yield ⟨none, r.snd.fst, r.snd.snd⟩)
    else pure (ForInStep.yield ⟨none, r.snd.fst, r.snd.snd⟩)

/-- Invariant of pass 2: `a0` is the assignment at the start of the
constraint, `a` the current one, `sv` the variables set so far. -/
def P2Inv (a0 a : PAsgn) (asgn : ByteArray) (sv : List Nat) : Prop :=
  AsgnRel asgn a ∧ (∀ v, a0.get v ≠ none → a.get v = a0.get v) ∧
    (∀ v, a.get v ≠ none → (v ∈ sv ↔ a0.get v = none))

theorem litValP_none_iff (a : PAsgn) (l : Nat) :
    litValP a (decLit l) = none ↔ a.get (l / 2) = none := by
  rw [litValP_decLit]
  split <;> simp

theorem p2Inv_set {a0 a : PAsgn} {asgn : ByteArray} {sv : List Nat}
    (hI : P2Inv a0 a asgn sv) (l : Nat) (h0 : a0.get (l / 2) = none) :
    P2Inv a0 (a.setLit (decLit l))
      (if l / 2 < asgn.size then asgn.set! (l / 2) ((l % 2).toUInt8 + 1) else asgn)
      (l / 2 :: sv) := by
  refine ⟨rel_set hI.1 l, ?_, ?_⟩
  · intro w hw
    rw [setLit_get, decLit_var]
    have : l / 2 ≠ w := by intro he; subst he; exact hw h0
    simp only [this, false_and, if_false]
    exact hI.2.1 w hw
  · intro w hw
    rw [setLit_get, decLit_var] at hw
    by_cases he : l / 2 = w
    · subst he; simp [h0]
    · simp only [he, false_and, if_false] at hw
      simp only [List.mem_cons, Ne.symm he, false_or]
      exact hI.2.2 w hw

theorem p2Body_eq {c : FConstr} {slack : Nat} {a0 a : PAsgn} {asgn : ByteArray}
    {sv : List Nat} (hI : P2Inv a0 a asgn sv) (i : Nat) :
    p2Body c slack i ⟨none, asgn, sv⟩ =
      if slack < c.coeffs[i]! then
        if litValP a (decLit c.lits[i]!) = none then
          pure (ForInStep.yield ⟨none,
            if c.lits[i]! / 2 < asgn.size then
              asgn.set! (c.lits[i]! / 2) ((c.lits[i]! % 2).toUInt8 + 1) else asgn,
            c.lits[i]! / 2 :: sv⟩)
        else if litValP a (decLit c.lits[i]!) = some false ∧ c.lits[i]! / 2 ∈ sv then
          pure (ForInStep.done ⟨some true, asgn, sv⟩)
        else pure (ForInStep.yield ⟨none, asgn, sv⟩)
      else pure (ForInStep.yield ⟨none, asgn, sv⟩) := by
  simp only [p2Body]
  rw [rel_zero hI.1, rel_false hI.1]
  by_cases hs : slack < c.coeffs[i]!
  · simp only [gt_iff_lt, hs, if_true]
    by_cases hn : litValP a (decLit c.lits[i]!) = none
    · simp only [hn, decide_true, if_true]
      split <;> rfl
    · simp only [hn, decide_false, Bool.false_eq_true, if_false]
      by_cases hm : c.lits[i]! / 2 ∈ sv <;>
      by_cases hf : litValP a (decLit c.lits[i]!) = some false <;> simp [hm, hf]
  · simp only [gt_iff_lt, hs, if_false]

theorem pass2_spec (c : FConstr) (slack : Nat) (a0 : PAsgn) :
    ∀ (L : List Nat) (a : PAsgn) (asgn : ByteArray) (sv : List Nat), P2Inv a0 a asgn sv →
    match assignLits a (forcedLits a0 slack (L.map (termAt c))) with
    | none => (Id.run (forIn L (⟨none, asgn, sv⟩ : P2State) (p2Body c slack))).fst = some true
    | some a' => (Id.run (forIn L (⟨none, asgn, sv⟩ : P2State) (p2Body c slack))).fst = none ∧
        AsgnRel (Id.run (forIn L (⟨none, asgn, sv⟩ : P2State) (p2Body c slack))).snd.fst a' := by
  intro L
  induction L with
  | nil =>
    intro a asgn sv hI
    simp only [List.map_nil, forcedLits, assignLits, List.forIn_nil]
    exact ⟨rfl, hI.1⟩
  | cons i is ih =>
    intro a asgn sv hI
    simp only [List.map_cons, termAt, forcedLits, List.forIn_cons, Id.run_bind]
    rw [p2Body_eq hI]
    by_cases hs : slack < c.coeffs[i]!
    · by_cases hn : litValP a (decLit c.lits[i]!) = none
      · have h0 : a0.get (c.lits[i]! / 2) = none := by
          rw [litValP_none_iff] at hn
          apply Classical.byContradiction
          intro h'
          exact h' (hI.2.1 _ h' ▸ hn)
        have h0' : litValP a0 (decLit c.lits[i]!) = none := (litValP_none_iff _ _).2 h0
        simp only [hs, hn, h0', and_self, if_true, assignLits, Id.run_pure]
        exact ih _ _ _ (p2Inv_set hI _ h0)
      · have hget : a.get (c.lits[i]! / 2) ≠ none := by rwa [litValP_none_iff] at hn
        by_cases h0 : litValP a0 (decLit c.lits[i]!) = none
        · have hmem : c.lits[i]! / 2 ∈ sv :=
            (hI.2.2 _ hget).2 ((litValP_none_iff _ _).1 h0)
          simp only [hs, h0, hn, hmem, and_self, and_true, if_true, if_false, assignLits]
          cases hv : litValP a (decLit c.lits[i]!) with
          | none => exact absurd hv hn
          | some b =>
            cases b with
            | false => simp
            | true =>
              exact ih a asgn sv hI
        · have hmem : c.lits[i]! / 2 ∉ sv := by
            intro hm
            exact h0 ((litValP_none_iff _ _).2 ((hI.2.2 _ hget).1 hm))
          simp only [hs, h0, hn, hmem, and_false, if_true, if_false, Id.run_pure]
          exact ih a asgn sv hI
    · simp only [hs, false_and, if_false, Id.run_pure]
      exact ih a asgn sv hI

theorem foldl_push_data (L : List Nat) (b : ByteArray) :
    (L.foldl (fun b _ => b.push 0) b).data = b.data ++ Array.replicate L.length 0 := by
  induction L generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ByteArray.data_push]
    rw [Array.push_eq_append, Array.append_assoc, ← Array.replicate_succ']

theorem init_rel (n : Nat) :
    AsgnRel (List.foldl (fun b _ => b.push 0) (ByteArray.emptyWithCapacity n) (List.range' 0 n))
      (Array.replicate n none) := by
  have hd := foldl_push_data (List.range' 0 n) (ByteArray.emptyWithCapacity n)
  simp only [List.length_range'] at hd
  have he : (ByteArray.emptyWithCapacity n).data = #[] := rfl
  rw [he, Array.empty_append] at hd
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
  generalize List.foldl (fun b _ => b.push 0) (ByteArray.emptyWithCapacity n)
    (List.range' 0 n) = asgn0 at hR ⊢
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
    have h1 := pass1_spec c hR (List.range' 0 c.lits.size) 0 0
    generalize List.foldl (p1Step c asgn0) ⟨0, 0⟩ (List.range' 0 c.lits.size) = p at h1 ⊢
    have hc' : c.coeffs.size = c.lits.size := hc
    rw [hc']
    generalize hT : List.map (termAt c) (List.range' 0 c.lits.size) = T at h1 ⊢
    have hpf : p.fst = activeSum a0 T := by rw [h1.1]; omega
    rw [hpf]
    by_cases hlt : activeSum a0 T < c.degree
    · simp [hlt]
    · simp only [hlt, if_false]
      generalize activeSum a0 T - c.degree = s at h1 ⊢
      by_cases hgt : p.snd > s
      · have hne : forcedLits a0 s T ≠ [] := by
          rcases (h1.2 s).1 hgt with h | h
          · omega
          · exact h
        have h2 := pass2_spec c s a0 (List.range' 0 c.lits.size) a0 asgn0 []
          ⟨hR, fun _ _ => rfl, fun v hv => by simp only [List.not_mem_nil, false_iff]; exact hv⟩
        rw [hT] at h2
        generalize forIn (List.range' 0 c.lits.size) (⟨none, asgn0, []⟩ : P2State)
          (p2Body c s) = q at h2 ⊢
        simp only [hgt, if_true]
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
            exact ih _ _ h2.2 hcs
      · have hfl : forcedLits a0 s T = [] := by
          apply Classical.byContradiction
          intro h
          exact hgt ((h1.2 s).2 (Or.inr h))
        simp only [hgt, if_false, hfl, Id.run_pure]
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
    rw [varBoundF_eq _ hwf, rupConflictF_eq _ _ hwf]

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
