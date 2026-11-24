/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.OPBSpec
import PBCatcher.Reflect

/-!
# The OPB normal form preserves the meaning of the statements

The normal form of `PBCatcher/OPBSpec.lean` §5 (nonnegative coefficients,
`≤` negated, `=` split, the degree clamped at `0`, `max:` negated) is not part
of the trusted specification: this file proves that it preserves the integer
meaning of §3 of `PBCatcher/OPBSpecCore.lean`.

* `normConstraint_sat_iff`: a valuation satisfies the normalized constraints
  of a constraint iff the induced assignment of the names satisfies the
  constraint.
* `normObjective_value`: the normalized objective value plus offset is the
  objective value (negated for `max:`).
* `varIndex_injOn`: the variable table gives distinct names of the file
  distinct indices.
* File-level corollaries (`OPBDenotes`): `formulaUnsat` of the instance gives
  `OPBUnsat`, `formulaSatisfiable` gives `OPBSatisfiable`, and `formulaBounds`
  on the normalized objective gives `OPBMinBounds` for a `min:` file and
  `OPBMaxBounds` with the signs turned for a `max:` file. A file without an
  objective has no bounds statement (its checker objective is the constant
  `0`).
-/

namespace PBCatcher.OPBSpec

open Sat.PB PBCatcher.Reflect

/-! ### One statement -/

/-- The integer value of a literal is the value of its index literal. -/
theorem litVal_eq (idx : String → Nat) (a : Sat.PB.Valuation) (ρ : String → Bool) (t : RawTerm)
    (h : a (idx t.name) = ρ t.name) : t.litVal ρ = (evalLit a (t.lit idx) : Int) := by
  unfold RawTerm.litVal RawTerm.lit
  cases hn : t.neg <;> cases hr : ρ t.name <;> simp [evalLit, h, hr]

/-- A normalized term evaluates to the signed term minus its negative part. -/
theorem normTerm_eval (a : Sat.PB.Valuation) (c : Int) (l : Literal) :
    ((normTerm c l).1 * evalLit a (normTerm c l).2 : Nat) + min c 0 = c * (evalLit a l : Int) := by
  have h1 := evalLit_negate_add a l
  unfold normTerm
  rcases evalLit_zero_or_one a l with h | h <;>
    (have h' : evalLit a l.negate = 1 - evalLit a l := by omega
     split
     · rename_i hc
       simp only [Int.natCast_mul, Int.toNat_of_nonneg hc, h]
       omega
     · rename_i hc
       simp only [Int.natCast_mul, h', h, Int.toNat_of_nonneg (show 0 ≤ -c by omega)]
       omega)

/-- `evalSum` of the normalized terms plus the negative part is the signed sum. -/
theorem evalSum_norm (idx : String → Nat) (a : Sat.PB.Valuation) (ρ : String → Bool) :
    ∀ ts : List RawTerm, (∀ t ∈ ts, a (idx t.name) = ρ t.name) →
      (evalSum a (ts.map fun t => normTerm t.coeff (t.lit idx)) : Int) + negSum ts =
        rawSum ρ ts
  | [], _ => by simp [evalSum, negSum, rawSum]
  | t :: ts, h => by
    have ih := evalSum_norm idx a ρ ts fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ht := normTerm_eval a t.coeff (t.lit idx)
    have hl := litVal_eq idx a ρ t (h t List.mem_cons_self)
    simp only [negSum, List.map_cons, List.sum_cons] at ih ⊢
    simp only [evalSum, rawSum, Int.natCast_add, hl]
    omega

theorem rawSum_negTerms (ρ : String → Bool) :
    ∀ ts : List RawTerm, rawSum ρ (negTerms ts) = - rawSum ρ ts
  | [] => by simp [rawSum, negTerms]
  | t :: ts => by
    have ih := rawSum_negTerms ρ ts
    simp only [negTerms, List.map_cons, rawSum, RawTerm.litVal] at ih ⊢
    rw [ih, Int.neg_mul]
    omega

theorem negTerms_name (ts : List RawTerm) :
    ∀ t ∈ negTerms ts, ∃ t' ∈ ts, t.name = t'.name := by
  intro t ht
  simp only [negTerms, List.mem_map] at ht
  obtain ⟨t', h1, rfl⟩ := ht
  exact ⟨t', h1, rfl⟩

/-- `geForm` is satisfied iff the signed sum reaches the right-hand side. -/
theorem geForm_sat_iff (idx : String → Nat) (a : Sat.PB.Valuation) (ρ : String → Bool)
    (ts : List RawTerm) (d : Int) (h : ∀ t ∈ ts, a (idx t.name) = ρ t.name) :
    (geForm idx ts d).sat a ↔ d ≤ rawSum ρ ts := by
  have he := evalSum_norm idx a ρ ts h
  simp only [geForm, Constr.sat]
  omega

/-- **Normalization preserves the meaning of a constraint**: under an
assignment `ρ` of the names and a valuation `a` that agrees with it through the
index map `idx` on the names of the constraint, `a` satisfies the normalized
constraints iff `ρ` satisfies the constraint over the integers. -/
theorem normConstraint_sat_iff (idx : String → Nat) (a : Sat.PB.Valuation) (ρ : String → Bool)
    (c : Constraint) (h : ∀ t ∈ c.terms, a (idx t.name) = ρ t.name) :
    (∀ x ∈ normConstraint idx c, x.sat a) ↔ c.holds ρ := by
  have hneg : ∀ ts : List RawTerm, (∀ t ∈ ts, a (idx t.name) = ρ t.name) →
      ∀ t ∈ negTerms ts, a (idx t.name) = ρ t.name := fun ts h t ht => by
    obtain ⟨t', h1, h2⟩ := negTerms_name ts t ht
    rw [h2]; exact h t' h1
  obtain ⟨ts, r, d⟩ := c
  simp only at h
  cases r with
  | ge => simp [normConstraint, Constraint.holds, geForm_sat_iff idx a ρ ts d h]
  | le =>
    simp only [normConstraint, Constraint.holds, List.mem_singleton, forall_eq,
      geForm_sat_iff idx a ρ _ _ (hneg ts h), rawSum_negTerms]
    omega
  | eq =>
    simp only [normConstraint, Constraint.holds, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, geForm_sat_iff idx a ρ _ _ (hneg ts h),
      geForm_sat_iff idx a ρ ts d h, rawSum_negTerms]
    omega

/-- **The normalized objective has the objective's value**: `objVal` of the
normalized terms plus the offset is the value of `Σ coeff · [lit] + const`,
negated for `max:`. -/
theorem normObjective_value (idx : String → Nat) (a : Sat.PB.Valuation) (ρ : String → Bool)
    (o : Objective) (h : ∀ t ∈ o.terms, a (idx t.name) = ρ t.name) :
    (objVal (normObjective idx o).terms a : Int) + (normObjective idx o).offset =
      if o.isMax then - o.value ρ else o.value ρ := by
  obtain ⟨m, ts, k⟩ := o
  simp only at h
  have hneg : ∀ t ∈ negTerms ts, a (idx t.name) = ρ t.name := fun t ht => by
    obtain ⟨t', h1, h2⟩ := negTerms_name ts t ht
    rw [h2]; exact h t' h1
  cases m with
  | false =>
    have he := evalSum_norm idx a ρ ts h
    simp only [normObjective, objVal, Objective.value, Bool.false_eq_true, ite_false]
    omega
  | true =>
    have he := evalSum_norm idx a ρ _ hneg
    simp only [normObjective, objVal, Objective.value, ite_true, rawSum_negTerms] at he ⊢
    omega

/-! ### The variable table is injective -/

theorem mem_termNames {sts : List Stmt} {st : Stmt} (hst : st ∈ sts) {t : RawTerm}
    (ht : t ∈ st.terms) : t.name ∈ termNames sts := by
  simp only [termNames, List.mem_flatMap, List.mem_map]
  exact ⟨st, hst, t, ht, rfl⟩

theorem xStep_fold_ge : ∀ (l : List String) (m : Nat), m ≤ l.foldl xStep m
  | [], _ => Nat.le_refl _
  | x :: l, m => by
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (xStep_fold_ge l _)
    unfold xStep; split <;> omega

theorem xStep_fold_mem : ∀ (l : List String) (m : Nat) (x : String) (i : Nat),
    x ∈ l → xIndex? x = some i → i + 1 ≤ l.foldl xStep m
  | [], _, _, _, h, _ => by simp at h
  | y :: l, m, x, i, h, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · refine Nat.le_trans ?_ (xStep_fold_ge l _)
      simp only [xStep, hx]; omega
    · exact xStep_fold_mem l _ x i h hx

theorem nameStep_fold_mono : ∀ (l : List String) (seen : List String) (x : String),
    x ∈ seen → x ∈ l.foldl nameStep seen
  | [], _, _, h => h
  | y :: l, seen, x, h => by
    simp only [List.foldl_cons]
    apply nameStep_fold_mono
    unfold nameStep; split
    · exact List.mem_append_left _ h
    · exact h

theorem nameStep_fold_mem : ∀ (l : List String) (seen : List String) (x : String),
    x ∈ l → xIndex? x = none → x ∈ l.foldl nameStep seen
  | [], _, _, h, _ => by simp at h
  | y :: l, seen, x, h, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · apply nameStep_fold_mono
      unfold nameStep
      split
      · simp
      · rename_i hc
        simpa [hx] using hc
    · exact nameStep_fold_mem l _ x h hx

theorem idxOf_injOn : ∀ (l : List String) (x y : String), x ∈ l → y ∈ l →
    l.idxOf x = l.idxOf y → x = y
  | [], _, _, h, _, _ => by simp at h
  | a :: l, x, y, hx, hy, h => by
    rw [List.idxOf_cons, List.idxOf_cons] at h
    by_cases ha : a = x <;> by_cases hb : a = y
    · exact ha.symm.trans hb
    · subst ha
      rw [show (a == y) = false by simpa using hb] at h
      simp at h
    · subst hb
      rw [show (a == x) = false by simpa using ha] at h
      simp at h
    · rw [show (a == x) = false by simpa using ha, show (a == y) = false by simpa using hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_right_cancel_iff] at h
      have hx' : x ∈ l := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact absurd h'.symm ha
        · exact h'
      have hy' : y ∈ l := by
        rcases List.mem_cons.mp hy with h' | h'
        · exact absurd h'.symm hb
        · exact h'
      exact idxOf_injOn l x y hx' hy' h

/-- Digit values. -/
def dval (l : List Char) : Nat := l.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0

/-- The value of a digit list after `acc`. -/
theorem digits_foldl (acc : Nat) (l : List Char) :
    l.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) acc = acc * 10 ^ l.length + dval l := by
  induction l generalizing acc with
  | nil => simp [dval]
  | cons d l ih =>
    simp only [dval, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, ih (10 * 0 + _)]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_succ, Nat.add_mul]
    rw [Nat.mul_comm 10 acc, Nat.mul_assoc acc 10, Nat.mul_comm 10 (10 ^ l.length)]
    omega

theorem dval_cons (d : Char) (l : List Char) :
    dval (d :: l) = (d.toNat - '0'.toNat) * 10 ^ l.length + dval l := by
  conv => lhs; simp only [dval, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
  exact digits_foldl _ l

theorem isDigit_toNat {d : Char} (h : d.isDigit) : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq,
    UInt32.le_iff_toNat_le] at h
  simp only [Char.toNat]; simpa using h

theorem dval_lt : ∀ l : List Char, l.all Char.isDigit → dval l < 10 ^ l.length
  | [], _ => by simp [dval]
  | d :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := dval_lt l h.2
    rw [dval_cons]
    have hd : d.toNat - '0'.toNat ≤ 9 := by
      have := isDigit_toNat h.1
      have : '0'.toNat = 48 := rfl
      omega
    simp only [List.length_cons, Nat.pow_succ]
    have := Nat.mul_le_mul_right (10 ^ l.length) hd
    rw [Nat.mul_comm (10 ^ l.length) 10]; omega

/-- Two digit lists of the same length with the same value are equal. -/
theorem dval_inj : ∀ l l' : List Char, l.length = l'.length → l.all Char.isDigit →
    l'.all Char.isDigit → dval l = dval l' → l = l'
  | [], [], _, _, _, _ => rfl
  | d :: l, d' :: l', hl, h, h', hv => by
    simp only [List.all_cons, Bool.and_eq_true, List.length_cons] at h h' hl
    have hl : l.length = l'.length := by omega
    rw [dval_cons, dval_cons, ← hl] at hv
    have e1 := dval_lt l h.2
    have e2 := dval_lt l' h'.2
    rw [← hl] at e2
    have hpos : 0 < 10 ^ l.length := Nat.pow_pos (by omega)
    have hq : d.toNat - '0'.toNat = d'.toNat - '0'.toNat := by
      have := congrArg (· / 10 ^ l.length) hv
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
        Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt e1, Nat.div_eq_of_lt e2, Nat.zero_add, Nat.zero_add] at this
    have hd : d = d' := by
      have a1 := isDigit_toNat h.1
      have a2 := isDigit_toNat h'.1
      have : '0'.toNat = 48 := rfl
      exact Char.toNat_inj.mp (by omega)
    subst hd
    rw [hq] at hv
    rw [dval_inj l l' hl h.2 h'.2 (by omega)]
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl

/-- A digit list with a leading digit `1`..`9` has a value of its length. -/
theorem dval_bounds (d : Char) (l : List Char) (hd : '1' ≤ d ∧ d ≤ '9')
    (h : l.all Char.isDigit) :
    10 ^ l.length ≤ dval (d :: l) ∧ dval (d :: l) < 10 ^ (l.length + 1) := by
  have hl := dval_lt l h
  rw [dval_cons]
  have : 1 ≤ d.toNat - '0'.toNat ∧ d.toNat - '0'.toNat ≤ 9 := by
    simp only [Char.le_def, UInt32.le_iff_toNat_le] at hd
    have : '0'.toNat = 48 := rfl
    have h1 : '1'.val.toNat = 49 := rfl
    have h9 : '9'.val.toNat = 57 := rfl
    simp only [Char.toNat] at this ⊢
    omega
  constructor
  · have := Nat.mul_le_mul_right (10 ^ l.length) this.1; omega
  · have := Nat.mul_le_mul_right (10 ^ l.length) this.2
    rw [Nat.pow_succ]; omega

theorem pow_ten_eq {a b : Nat} (h : 10 ^ a < 10 ^ (b + 1)) (h' : 10 ^ b < 10 ^ (a + 1)) :
    a = b := by
  have h1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp h
  have h2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp h'
  omega

theorem natOf?_eq_some {ds : List Char} {n : Nat} (h : natOf? ds = some n) :
    ds.all Char.isDigit ∧ dval ds = n := by
  unfold natOf? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp only [Option.some.injEq] at h
    exact ⟨hc.2, h⟩
  · simp at h

/-- `x<N>` names are determined by their index. -/
theorem xIndex_inj {x y : String} {i : Nat} (hx : xIndex? x = some i)
    (hy : xIndex? y = some i) : x = y := by
  unfold xIndex? at hx hy
  split at hx <;> try simp at hx
  split at hy <;> try simp at hy
  rename_i d ds hxl _ d' ds' hyl
  obtain ⟨hd, n, hn, rfl⟩ := hx
  obtain ⟨hd', n', hn', hnn⟩ := hy
  obtain ⟨ha, hv⟩ := natOf?_eq_some hn
  obtain ⟨hb, hv'⟩ := natOf?_eq_some hn'
  simp only [List.all_cons, Bool.and_eq_true] at ha hb
  have b1 := dval_bounds d ds hd ha.2
  have b2 := dval_bounds d' ds' hd' hb.2
  have hv2 : dval (d :: ds) = dval (d' :: ds') := by omega
  have hlen : ds.length = ds'.length := by apply pow_ten_eq <;> omega
  have := dval_inj (d :: ds) (d' :: ds') (by simp [hlen]) (by simp [ha.1, ha.2])
    (by simp [hb.1, hb.2]) hv2
  rw [← String.ofList_toList (s := x), ← String.ofList_toList (s := y), hxl, hyl, this]

/-- **The variable table is injective** on the names of the file. -/
theorem varIndex_injOn (sts : List Stmt) {x y : String} (hx : x ∈ termNames sts)
    (hy : y ∈ termNames sts) (h : varIndex sts x = varIndex sts y) : x = y := by
  unfold varIndex at h
  cases ex : xIndex? x <;> cases ey : xIndex? y <;> simp only [ex, ey] at h
  · exact idxOf_injOn (otherNames sts) x y (nameStep_fold_mem _ [] x hx ex)
      (nameStep_fold_mem _ [] y hy ey) (by omega)
  · rename_i j
    have := xStep_fold_mem _ 0 y j hy ey
    simp only [xBound] at h; omega
  · rename_i j
    have := xStep_fold_mem _ 0 x j hx ex
    simp only [xBound] at h; omega
  · rename_i j j'
    subst h; exact xIndex_inj ex ey

/-- The valuation of the indices induced by an assignment of the names. -/
def valOf (sts : List Stmt) (ρ : String → Bool) : Sat.PB.Valuation := fun i =>
  match (termNames sts).find? (fun x => varIndex sts x == i) with
  | some x => ρ x
  | none => false

theorem valOf_varIndex (sts : List Stmt) (ρ : String → Bool) {x : String}
    (hx : x ∈ termNames sts) : valOf sts ρ (varIndex sts x) = ρ x := by
  unfold valOf
  split
  · rename_i y hy
    have h1 := List.find?_some hy
    have h2 := List.mem_of_find?_eq_some hy
    rw [varIndex_injOn sts h2 hx (by simpa using h1)]
  · rename_i hn
    simp only [List.find?_eq_none] at hn
    exact absurd (by simp) (hn x hx)


/-! ### File level -/

theorem constraint_mem_stmts {F : File} {c : Constraint} (hc : c ∈ F.constraints) :
    Stmt.constraint c ∈ F.stmts := by
  simp only [File.stmts, List.mem_append, List.mem_map]
  exact Or.inr ⟨c, hc, rfl⟩

theorem objective_mem_stmts {F : File} {o : Objective} (ho : F.objective = some o) :
    Stmt.objective o ∈ F.stmts := by
  simp [File.stmts, ho]

/-- The constraints of `instanceOf F` hold under `a` iff the agreeing
assignment `ρ` is a solution of the file. -/
theorem formulaSat_iff (F : File) (a : Sat.PB.Valuation) (ρ : String → Bool)
    (h : ∀ x ∈ termNames F.stmts, a (varIndex F.stmts x) = ρ x) :
    FormulaSat (instanceOf F).constrs a ↔ F.Solution ρ := by
  simp only [FormulaSat, instanceOf, List.toList_toArray, List.mem_flatMap, File.Solution]
  have hc : ∀ c ∈ F.constraints, ∀ t ∈ c.terms, a (varIndex F.stmts t.name) = ρ t.name :=
    fun c hc t ht => h _ (mem_termNames (constraint_mem_stmts hc) (by simpa [Stmt.terms] using ht))
  constructor
  · intro hx c hcm
    exact (normConstraint_sat_iff _ a ρ c (hc c hcm)).mp fun x hx' => hx x ⟨c, hcm, hx'⟩
  · rintro hs x ⟨c, hcm, hx⟩
    exact (normConstraint_sat_iff _ a ρ c (hc c hcm)).mpr (hs c hcm) x hx

/-- The objective value the checker sees is the value of the file's
objective, negated for `max:`. -/
theorem objValue_eq (F : File) {o : Objective} (ho : F.objective = some o)
    (a : Sat.PB.Valuation) (ρ : String → Bool)
    (h : ∀ x ∈ termNames F.stmts, a (varIndex F.stmts x) = ρ x) :
    (objVal (instanceOf F).objTerms a : Int) + (instanceOf F).objOffset =
      if o.isMax then - o.value ρ else o.value ρ := by
  simp only [OPBInstance.objTerms, OPBInstance.objOffset, instanceOf, ho, Option.map_some]
  exact normObjective_value _ a ρ o fun t ht =>
    h _ (mem_termNames (objective_mem_stmts ho) (by simpa [Stmt.terms] using ht))

/-- `OPBDenotes` unfolded: the file of the text and the instance built from it. -/
theorem OPBDenotes.exists {s : String} {I : OPBInstance} (h : OPBDenotes s I) :
    ∃ F, readFile s = some F ∧ instanceOf F = I := by
  simp only [OPBDenotes, opbSpec] at h
  cases hr : readFile s with
  | none => simp [hr] at h
  | some F =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨F, rfl, h⟩

/-- **Unsatisfiability of the instance is unsatisfiability of the text.** -/
theorem OPBDenotes.unsat {s : String} {I : OPBInstance} (h : OPBDenotes s I)
    (hu : formulaUnsat I.constrs) : OPBUnsat s := by
  obtain ⟨F, hr, rfl⟩ := h.exists
  refine ⟨F, hr, fun ρ hs => ?_⟩
  obtain ⟨c, hc, hn⟩ := hu (valOf F.stmts ρ)
  exact hn (((formulaSat_iff F _ ρ fun x hx => valOf_varIndex F.stmts ρ hx).mpr hs) c hc)

/-- A solution of the instance gives a solution of the text. -/
theorem OPBDenotes.satisfiable {s : String} {I : OPBInstance} (h : OPBDenotes s I)
    (hs : formulaSatisfiable I.constrs) : OPBSatisfiable s := by
  obtain ⟨F, hr, rfl⟩ := h.exists
  obtain ⟨a, ha⟩ := hs
  exact ⟨F, hr, fun x => a (varIndex F.stmts x), (formulaSat_iff F a _ fun _ _ => rfl).mp ha⟩

/-- The file's objective behind the normalized objective of its instance. -/
theorem instanceOf_objective {F : File} {o : OPBObjective}
    (ho : (instanceOf F).objective = some o) :
    ∃ f, F.objective = some f ∧ f.isMax = o.fromMax := by
  simp only [instanceOf] at ho
  cases hf : F.objective with
  | none => simp [hf] at ho
  | some f =>
    rw [hf, Option.map_some, Option.some.injEq] at ho
    subst ho
    exact ⟨f, rfl, by obtain ⟨m, ts, k⟩ := f; rfl⟩

/-- **Bounds on the normalized objective of a `min:` file are bounds on the
minimum of the text's objective.** -/
theorem OPBDenotes.minBounds {s : String} {I : OPBInstance} (h : OPBDenotes s I)
    {o : OPBObjective} (ho : I.objective = some o) (hm : o.fromMax = false)
    {lb ub : Option Int} (hb : formulaBounds I.constrs I.objTerms I.objOffset lb ub) :
    OPBMinBounds s lb ub := by
  obtain ⟨F, hr, rfl⟩ := h.exists
  obtain ⟨f, hf, hfm⟩ := instanceOf_objective ho
  rw [hm] at hfm
  obtain ⟨hlb, hub⟩ := hb
  have hv : ∀ ρ, ∀ x ∈ termNames F.stmts, valOf F.stmts ρ (varIndex F.stmts x) = ρ x :=
    fun ρ x hx => valOf_varIndex F.stmts ρ hx
  refine ⟨F, f, hr, hf, hfm, ?_, ?_⟩
  · cases lb with
    | none =>
      intro ρ hs
      exact hlb (valOf F.stmts ρ) ((formulaSat_iff F _ ρ (hv ρ)).mpr hs)
    | some lb =>
      intro ρ hs
      have := hlb (valOf F.stmts ρ) ((formulaSat_iff F _ ρ (hv ρ)).mpr hs)
      rwa [objValue_eq F hf _ ρ (hv ρ), hfm, ite_eq_right (by simp)] at this
  · cases ub with
    | none => trivial
    | some ub =>
      obtain ⟨a, ha, hle⟩ := hub
      refine ⟨fun x => a (varIndex F.stmts x), (formulaSat_iff F a _ fun _ _ => rfl).mp ha, ?_⟩
      rwa [objValue_eq F hf a _ (fun _ _ => rfl), hfm, ite_eq_right (by simp)] at hle

/-- **Bounds on the normalized objective of a `max:` file are bounds on the
maximum of the text's objective**, with the signs turned: the checker's
`formulaBounds` with lower bound `-ub` and upper bound `-lb` (the normalized
objective is `-f`) gives `OPBMaxBounds s lb ub`. -/
theorem OPBDenotes.maxBounds {s : String} {I : OPBInstance} (h : OPBDenotes s I)
    {o : OPBObjective} (ho : I.objective = some o) (hm : o.fromMax = true)
    {lb ub : Option Int}
    (hb : formulaBounds I.constrs I.objTerms I.objOffset (ub.map (- ·)) (lb.map (- ·))) :
    OPBMaxBounds s lb ub := by
  obtain ⟨F, hr, rfl⟩ := h.exists
  obtain ⟨f, hf, hfm⟩ := instanceOf_objective ho
  rw [hm] at hfm
  obtain ⟨hlb, hub⟩ := hb
  have hv : ∀ ρ, ∀ x ∈ termNames F.stmts, valOf F.stmts ρ (varIndex F.stmts x) = ρ x :=
    fun ρ x hx => valOf_varIndex F.stmts ρ hx
  refine ⟨F, f, hr, hf, hfm, ?_, ?_⟩
  · cases ub with
    | none =>
      intro ρ hs
      exact hlb (valOf F.stmts ρ) ((formulaSat_iff F _ ρ (hv ρ)).mpr hs)
    | some ub =>
      intro ρ hs
      have := hlb (valOf F.stmts ρ) ((formulaSat_iff F _ ρ (hv ρ)).mpr hs)
      rw [objValue_eq F hf _ ρ (hv ρ), hfm, ite_eq_left rfl] at this
      simp only at this
      omega
  · cases lb with
    | none => trivial
    | some lb =>
      obtain ⟨a, ha, hle⟩ := hub
      refine ⟨fun x => a (varIndex F.stmts x), (formulaSat_iff F a _ fun _ _ => rfl).mp ha, ?_⟩
      rw [objValue_eq F hf a _ (fun _ _ => rfl), hfm, ite_eq_left rfl] at hle
      simp only at hle
      omega

end PBCatcher.OPBSpec
