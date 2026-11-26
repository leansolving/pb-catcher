/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.NormalizeFRefine
import PBCatcher.Reflect

/-!
# Constraint-level operations of the fast checker equal the verified ones

For each operation on `FConstr` used by the fast step loop
(`ReflectFast.lean`), an equation with its verified counterpart on the
decoded constraint (`fromFConstr`) and, for the operations that return a
constraint, the preservation of the invariant `FInv` (defined in
`NormalizeFRefine.lean`: parallel arrays of equal size, truthful block flag). The pol stack
machine `execFPolRPNBool` is related to `execPolRPNBool` under the database
relation `DBRel`.

Main results:
* conversion: `fromFConstr_toFConstr`, `toFConstr_inv` (via `isBlock_spec`);
* normalization: `normalizeFConstr_eq`, `normalizeFConstr_inv`,
  `normalizeFConstr_toFConstr`, via `twoBlocksWith_eq` (in
  `NormalizeFRefine.lean`), `twoBlocksWith_inv` and `twoBlocks_ren`;
* operations: `addFConstrs_eq`, `mulFConstr_eq`, `divFConstr_eq`,
  `saturateFConstr_eq`, `weakenFConstr_eq`, `lowerRhs_eq`, `litAxiomF_eq`,
  `cgDivFConstr_eq`, `mirFConstr_eq`, `mirVarFConstr_eq`, `stripZeroF_eq`,
  `negateWith_eq`, `rupNegateF_eq`, `coeffSum_eq`, `isContra_eq`,
  `impliesSyntacticF_eq`, `constrKey_eq_iff`, and the `_inv` lemmas of the
  operations that return a constraint;
* pol: `execFPolOne_eq`, `execFPolOps_eq` (a run of weakenings in one pass:
  `weakenRunF_rel`, `weakSteps_blk`, `normalizeConstr_blk`), `execFPolRPNBool_eq`;
* helpers for the step loop: `DBRel_insert` and relatives, `fromConstrs_rel`,
  `mkFDBRec_rel`, `insertAllF_rel`, `redGoalOfF_eq`, `allIdsF_contains`,
  `DBRel_keys_all`, `checkSolutionValsF_eq`, `rup_step_eq`, `pbc_neg_eq`
  (the hash-set solution check at the conclusion, `conclusionClaimF_eq`, is
  proved in `StepRefine.lean`).
-/

namespace PBCatcher.Reflect.Fast

open PBCatcher PBCatcher.NormRefine
open Sat.PB (Term)

/-! ### Array helpers -/

theorem getElem!_map_nat (a : Array Nat) (f : Nat → Nat) (i : Nat) (h : i < a.size) :
    (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos (a.map f) i (by simpa using h), getElem!_pos a i h]
  simp

theorem decA_mapC (cs ls : Array Nat) (f : Nat → Nat) :
    decA (cs.map f) ls = (decA cs ls).map (fun t => (f t.1, t.2)) := by
  unfold decA
  rw [List.map_map, Array.size_map]
  apply List.map_congr_left
  intro i hi
  rw [getElem!_map_nat _ _ _ (List.mem_range.mp hi)]
  rfl

theorem decA_negL (cs ls : Array Nat) (hs : cs.size = ls.size) :
    decA cs (ls.map (· ^^^ 1)) = (decA cs ls).map (fun t => (t.1, t.2.negate)) := by
  unfold decA
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' : i < ls.size := by rw [← hs]; exact List.mem_range.mp hi
  simp only [Function.comp]
  rw [getElem!_map_nat _ _ _ hi', litOfCode_xor]

theorem fromFConstr_mk (cs ls : Array Nat) (d s : Nat) :
    fromFConstr ⟨cs, ls, d, s⟩ = ⟨decA cs ls, d⟩ := fromFConstr_dec _

/-! ### Blocks -/

theorem BlockOn_congr {c c' : FConstr} (h1 : c.coeffs = c'.coeffs) (h2 : c.lits = c'.lits)
    {s e : Nat} (h : BlockOn c s e) : BlockOn c' s e := by
  unfold BlockOn at *
  rw [← h1, ← h2]; exact h

/-- A truthful flag transfers along a change that keeps the size and the
flag and maps blocks to blocks. -/
theorem SplitInv_transfer {c c' : FConstr} (hs : c'.split = c.split)
    (hn : c'.coeffs.size = c.coeffs.size)
    (hb : ∀ s e, e ≤ c.coeffs.size → BlockOn c s e → BlockOn c' s e) (h : SplitInv c) :
    SplitInv c' := by
  unfold SplitInv at *
  rw [hs, hn]
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, hb _ _ (Nat.le_refl _) h2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, hb _ _ (by omega) h3, hb _ _ (Nat.le_refl _) h4⟩)

theorem BlockOn_mapC (c : FConstr) (f : Nat → Nat) (hf : ∀ a, a ≠ 0 → f a ≠ 0) (d s' : Nat)
    {s e : Nat} (he : e ≤ c.coeffs.size) (h : BlockOn c s e) :
    BlockOn ⟨c.coeffs.map f, c.lits, d, s'⟩ s e := by
  refine ⟨fun p h1 h2 => ?_, h.2⟩
  show (c.coeffs.map f)[p]! ≠ 0
  rw [getElem!_map_nat _ _ _ (by omega)]
  exact hf _ (h.1 p h1 h2)

theorem SplitInv_mapC (c : FConstr) (f : Nat → Nat) (hf : ∀ a, a ≠ 0 → f a ≠ 0) (d : Nat)
    (h : SplitInv c) : SplitInv ⟨c.coeffs.map f, c.lits, d, c.split⟩ :=
  SplitInv_transfer (c := c) rfl (by simp) (fun _ _ he hb => BlockOn_mapC c f hf d _ he hb) h

theorem xor_one_inj {a b : Nat} (h : a ^^^ 1 = b ^^^ 1) : a = b := by
  have := congrArg (· ^^^ 1) h
  simpa only [xor_xor_one] using this

theorem BlockOn_negL (c : FConstr) (hwf : FWF c) (d s' : Nat) {s e : Nat}
    (he : e ≤ c.coeffs.size) (h : BlockOn c s e) :
    BlockOn ⟨c.coeffs, c.lits.map (· ^^^ 1), d, s'⟩ s e := by
  have hwf' : c.coeffs.size = c.lits.size := hwf
  refine ⟨h.1, fun p q h1 h2 h3 => ?_⟩
  show (c.lits.map (· ^^^ 1))[q]! ≠ (c.lits.map (· ^^^ 1))[p]! ∧
    (c.lits.map (· ^^^ 1))[q]! ≠ (c.lits.map (· ^^^ 1))[p]! ^^^ 1
  rw [getElem!_map_nat _ _ _ (by omega), getElem!_map_nat _ _ _ (by omega)]
  obtain ⟨g1, g2⟩ := h.2 p q h1 h2 h3
  refine ⟨fun e => g1 (xor_one_inj e), fun e => g2 ?_⟩
  rw [xor_xor_one] at e
  rw [← e, xor_xor_one]

theorem SplitInv_negL (c : FConstr) (hwf : FWF c) (d : Nat) (h : SplitInv c) :
    SplitInv ⟨c.coeffs, c.lits.map (· ^^^ 1), d, c.split⟩ :=
  SplitInv_transfer (c := c) rfl (by simp) (fun _ _ he hb => BlockOn_negL c hwf d _ he hb) h

theorem SplitInv_degree (c : FConstr) (d : Nat) : SplitInv c → SplitInv { c with degree := d } :=
  SplitInv_transfer (c := c) rfl rfl (fun _ _ _ hb => BlockOn_congr rfl rfl hb)

/-! ### Coefficient sum, contradiction test -/

theorem foldl_add_eq (L : List Nat) (a : Nat) : L.foldl (· + ·) a = a + L.sum := by
  induction L generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.sum_cons]; omega

theorem coeffSumR_eq (L : List Term) : Sat.PB.coeffSumR L = (L.map (·.1)).sum := by
  induction L with
  | nil => rfl
  | cons t L ih => obtain ⟨a, l⟩ := t; simp [Sat.PB.coeffSumR, ih]

theorem decA_fst (cs ls : Array Nat) : (decA cs ls).map (·.1) = cs.toList := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, decA_getElem]
    simp at h2
    simp [h2]

theorem coeffSum_eq (c : FConstr) : c.coeffSum = (fromFConstr c).coeffSum := by
  rw [fromFConstr_dec]
  unfold FConstr.coeffSum Sat.PB.Constr.coeffSum
  rw [← Array.foldl_toList, foldl_add_eq, coeffSumR_eq, decA_fst]
  simp

theorem isContra_eq (c : FConstr) : c.isContra = (fromFConstr c).isContra := by
  unfold FConstr.isContra Sat.PB.Constr.isContra
  rw [coeffSum_eq, fromFConstr_degree]

/-! ### Conversion -/

theorem fromFConstr_toFConstr (c : Constr) : fromFConstr (toFConstr c) = c := by
  rw [fromFConstr_dec]
  show (⟨decA (c.terms.toArray.map (·.1)) (c.terms.toArray.map (litCode ·.2)), c.degree⟩ :
    Constr) = c
  rw [decA_encode]

/-! ### Block test `isBlock` -/

theorem boolArr_getElem!_eq (a : Array Bool) (k : Nat) : a[k]! = a[k]?.getD false := by
  by_cases h : k < a.size <;> simp [h]

theorem boolArr_getElem!_set! (a : Array Bool) (i : Nat) (v : Bool) (j : Nat) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [boolArr_getElem!_eq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < a.size <;> simp [h2]
  · simp [h1]

theorem boolArr_getElem!_replicate (n j : Nat) : (Array.replicate n false)[j]! = false := by
  simp only [boolArr_getElem!_eq, Array.getElem?_replicate]
  split <;> rfl

theorem isBlockDense_spec (coeffs lits : Array Nat) (d s : Nat)
    (h : isBlockDense coeffs lits = true) : BlockOn ⟨coeffs, lits, d, s⟩ 0 coeffs.size := by
  unfold isBlockDense at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  split at h
  · rename_i h0
    have : coeffs.size = 0 := by simpa using h0
    exact ⟨fun p _ hp => absurd hp (by omega), fun p q _ _ hq => absurd hq (by omega)⟩
  · generalize hr1 : forIn (m := Id) (List.range' 0 coeffs.size) _ _ = r1 at h
    have H1 : r1.fst = some false ∨ (r1.fst = none ∧
        ∀ i, i < coeffs.size → coeffs[i]! ≠ 0 ∧ lits[i]! ≤ r1.snd) := by
      rw [← hr1]
      refine forIn_range'_done0 (fun k (r : Option Bool × Nat) => r.fst = none ∧
        ∀ i, i < k → coeffs[i]! ≠ 0 ∧ lits[i]! ≤ r.snd) (fun d => d.fst = some false) _ _ _
        ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ ?_
      intro k r hk ⟨_, h2⟩
      split
      · left; exact ⟨_, rfl, rfl⟩
      · rename_i hz
        have hz' : coeffs[k]! ≠ 0 := by simpa using hz
        split
        · rename_i hgt
          right; refine ⟨⟨none, lits[k]!⟩, rfl, rfl, fun i hi => ?_⟩
          show coeffs[i]! ≠ 0 ∧ lits[i]! ≤ lits[k]!
          by_cases hik : i = k
          · subst hik; exact ⟨hz', Nat.le_refl _⟩
          · have := h2 i (by omega); exact ⟨this.1, by omega⟩
        · rename_i hgt
          right; refine ⟨⟨none, r.snd⟩, rfl, rfl, fun i hi => ?_⟩
          show coeffs[i]! ≠ 0 ∧ lits[i]! ≤ r.snd
          by_cases hik : i = k
          · subst hik; exact ⟨hz', by omega⟩
          · exact h2 i (by omega)
    simp only [Id.run_bind] at h
    rcases H1 with hd | ⟨hn, hP⟩
    · have hd' : (Id.run r1).fst = some false := hd
      simp [hd'] at h
    · have hn' : (Id.run r1).fst = none := hn
      rw [hn'] at h
      simp only at h
      generalize hM : (Id.run r1).snd = M at h
      have hP' : ∀ i, i < coeffs.size → coeffs[i]! ≠ 0 ∧ lits[i]! ≤ M := by
        rw [← hM]; exact hP
      have hD : ∀ p q, p < q → q < coeffs.size → lits[q]! ≠ lits[p]! ∧ lits[q]! ≠ lits[p]! ^^^ 1 := by
        split at h
        · generalize hr2 : forIn (m := Id) (List.range' 0 coeffs.size)
            (⟨none, PUnit.unit⟩ : Option Bool × PUnit) _ = r2 at h
          have H2 : r2.fst = some false ∨ (r2.fst = none ∧ ∀ p, p < coeffs.size → ∀ q, p < q →
              q < coeffs.size → lits[q]! / 2 ≠ lits[p]! / 2) := by
            rw [← hr2]
            refine forIn_range'_done0 (fun k (r : Option Bool × PUnit) => r.fst = none ∧
              ∀ p, p < k → ∀ q, p < q → q < coeffs.size → lits[q]! / 2 ≠ lits[p]! / 2)
              (fun d => d.fst = some false) _ _ _
              ⟨rfl, fun p hp => absurd hp (Nat.not_lt_zero _)⟩ ?_
            intro k r hk ⟨_, h2⟩
            generalize hr3 : forIn (m := Id) (List.range' (k + 1) (coeffs.size - (k + 1)))
              (⟨none, PUnit.unit⟩ : Option Bool × PUnit) _ = r3
            have H3 : r3.fst = some false ∨ (r3.fst = none ∧ ∀ q, k + 1 ≤ q →
                q < k + 1 + (coeffs.size - (k + 1)) → lits[q]! / 2 ≠ lits[k]! / 2) := by
              rw [← hr3]
              refine forIn_range'_done (fun j (r : Option Bool × PUnit) => r.fst = none ∧
                ∀ q, k + 1 ≤ q → q < j → lits[q]! / 2 ≠ lits[k]! / 2)
                (fun d => d.fst = some false) _ (k + 1) (coeffs.size - (k + 1)) _
                ⟨rfl, fun q h1 h2 => absurd h2 (by omega)⟩ ?_
              intro j r hj1 hj2 ⟨_, g2⟩
              split
              · left; exact ⟨_, rfl, rfl⟩
              · rename_i hne
                right; refine ⟨_, rfl, rfl, fun q hq1 hq2 => ?_⟩
                by_cases hqj : q = j
                · subst hqj; simpa using hne
                · exact g2 q hq1 (by omega)
            rcases H3 with hd3 | ⟨hn3, hP3⟩
            · obtain ⟨f3, u3⟩ := r3
              simp only at hd3; subst hd3
              left; exact ⟨_, rfl, rfl⟩
            · obtain ⟨f3, u3⟩ := r3
              simp only at hn3; subst hn3
              right; refine ⟨_, rfl, rfl, fun p hp q hpq hq => ?_⟩
              by_cases hpk : p = k
              · subst hpk; exact hP3 q hpq (by omega)
              · exact h2 p (by omega) q hpq hq
          rcases H2 with hd2 | ⟨_, hP2⟩
          · obtain ⟨f2, u2⟩ := r2
            simp only at hd2; subst hd2
            simp [Id.run] at h
          · intro p q hpq hq
            have hv := hP2 p (by omega) q hpq hq
            refine ⟨fun e => hv (by rw [e]), fun e => hv (by rw [e, xor_one_div])⟩
        · generalize hr4 : forIn (m := Id) (List.range' 0 coeffs.size)
            (⟨none, Array.replicate (M + 2) false⟩ : Option Bool × Array Bool) _ = r4 at h
          have H4 : r4.fst = some false ∨ (r4.fst = none ∧ r4.snd.size = M + 2 ∧
              (∀ l, r4.snd[l]! = true → ∃ p, p < coeffs.size ∧ lits[p]! = l) ∧
              (∀ p, p < coeffs.size → r4.snd[lits[p]!]! = true) ∧ ∀ p q, p < q → q < coeffs.size →
              lits[q]! ≠ lits[p]! ∧ lits[q]! ≠ lits[p]! ^^^ 1) := by
            rw [← hr4]
            refine forIn_range'_done0 (fun k (r : Option Bool × Array Bool) =>
              r.fst = none ∧ r.snd.size = M + 2 ∧ (∀ l, r.snd[l]! = true → ∃ p, p < k ∧ lits[p]! = l) ∧
              (∀ p, p < k → r.snd[lits[p]!]! = true) ∧
              (∀ p q, p < q → q < k → lits[q]! ≠ lits[p]! ∧ lits[q]! ≠ lits[p]! ^^^ 1))
              (fun d => d.fst = some false) _ coeffs.size _
              (by
                refine ⟨rfl, by simp, ?_, ?_, ?_⟩
                · intro l hl; dsimp only at hl; rw [boolArr_getElem!_replicate] at hl; cases hl
                · intro p hp; exact absurd hp (Nat.not_lt_zero _)
                · intro p q _ hq; exact absurd hq (Nat.not_lt_zero _))
              ?_
            intro k r hk ⟨_, g1, g2, g3, g4⟩
            split
            · left; exact ⟨_, rfl, rfl⟩
            · rename_i hns
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
              obtain ⟨hs1, hs2⟩ := hns
              have hlk : lits[k]! < M + 2 := by have := (hP' k hk).2; omega
              right
              refine ⟨⟨none, r.snd.set! lits[k]! true⟩, rfl, rfl, by simp [g1], ?_, ?_, ?_⟩
              · intro l hl
                simp only at hl
                rw [boolArr_getElem!_set!] at hl
                split at hl
                · rename_i he; exact ⟨k, by omega, he.1⟩
                · obtain ⟨p, hp, hpl⟩ := g2 l hl; exact ⟨p, by omega, hpl⟩
              · intro p hp
                simp only
                rw [boolArr_getElem!_set!]
                split
                · rfl
                · rename_i hne
                  by_cases hpk : p = k
                  · subst hpk; exact absurd ⟨rfl, by omega⟩ hne
                  · exact g3 p (by omega)
              · intro p q hpq hq
                by_cases hqk : q = k
                · subst hqk
                  refine ⟨fun e => ?_, fun e => ?_⟩
                  · have := g3 p hpq; rw [← e, hs1] at this; cases this
                  · have := g3 p hpq
                    rw [show lits[p]! = lits[q]! ^^^ 1 by rw [e, xor_xor_one], hs2] at this
                    cases this
                · exact g4 p q hpq (by omega)
          rcases H4 with hd4 | ⟨-, -, -, -, hP4⟩
          · obtain ⟨f4, u4⟩ := r4
            simp only at hd4; subst hd4
            simp [Id.run] at h
          · exact hP4
      refine ⟨fun p _ hp => (hP' p hp).1, fun p q _ hpq hq => hD p q hpq hq⟩

/-! ### Dense renaming of literal codes keeps blocks -/

theorem keepCodes_false {n : Nat} {lits : Array Nat} (h : ¬ keepCodes n lits = true) :
    n = lits.size := by
  unfold keepCodes at h
  cases h1 : (n != lits.size)
  · simpa using h1
  · rw [h1] at h; simp at h

/-- Blocks of the renamed codes are blocks of the original codes. -/
theorem BlockOn_renFrom (coeffs ls ds inv : Array Nat) (d s : Nat)
    (hn : coeffs.size = ls.size) (h2 : ∀ p, p < ls.size → renCode inv ds[p]! = ls[p]!)
    (h3 : ∀ p q, p < ls.size → q < ls.size → ls[p]! / 2 = ls[q]! / 2 → ds[p]! / 2 = ds[q]! / 2)
    (hb : BlockOn ⟨coeffs, ds, d, s⟩ 0 coeffs.size) : BlockOn ⟨coeffs, ls, d, s⟩ 0 coeffs.size := by
  refine ⟨hb.1, fun p q hp hpq hq => ?_⟩
  obtain ⟨g1, g2⟩ := hb.2 p q hp hpq hq
  show ls[q]! ≠ ls[p]! ∧ ls[q]! ≠ ls[p]! ^^^ 1
  simp only at g1 g2
  have hpm : ls[p]! % 2 = ds[p]! % 2 := by rw [← h2 p (by omega), renCode_mod]
  have hqm : ls[q]! % 2 = ds[q]! % 2 := by rw [← h2 q (by omega), renCode_mod]
  refine ⟨fun e => g1 (code_eq_of _ _ (h3 q p (by omega) (by omega) (by rw [e])) (by omega)),
    fun e => g2 (code_eq_xor _ _ (h3 q p (by omega) (by omega) (by rw [e, xor_one_div])) ?_)⟩
  rw [← hqm, ← hpm, e, xor_one_mod]
  omega

/-- Blocks of the original codes are blocks of the renamed codes. -/
theorem BlockOn_renTo (c : FConstr) (ds inv : Array Nat) {s e : Nat}
    (h2 : ∀ p, p < e → renCode inv ds[p]! = c.lits[p]!) (hb : BlockOn c s e) :
    BlockOn { c with lits := ds } s e := by
  refine ⟨hb.1, fun p q hp hpq hq => ?_⟩
  obtain ⟨g1, g2⟩ := hb.2 p q hp hpq hq
  show ds[q]! ≠ ds[p]! ∧ ds[q]! ≠ ds[p]! ^^^ 1
  exact ⟨fun e' => g1 (by rw [← h2 q hq, ← h2 p (by omega), e']),
    fun e' => g2 (by rw [← h2 q hq, ← h2 p (by omega), e', renCode_xor])⟩

/-- Mapping the codes back keeps blocks when `inv` is injective on the
variables of the block. -/
theorem BlockOn_renMap (r : FConstr) (inv : Array Nat) (P : Nat → Prop)
    (Hinj : ∀ v w, P v → P w → inv[v]! = inv[w]! → v = w) {s e : Nat} (he : e ≤ r.lits.size)
    (hP : ∀ p, p < e → P (r.lits[p]! / 2)) (hb : BlockOn r s e) :
    BlockOn { r with lits := r.lits.map (renCode inv) } s e := by
  refine ⟨hb.1, fun p q hp hpq hq => ?_⟩
  obtain ⟨g1, g2⟩ := hb.2 p q hp hpq hq
  show (r.lits.map (renCode inv))[q]! ≠ (r.lits.map (renCode inv))[p]! ∧
    (r.lits.map (renCode inv))[q]! ≠ (r.lits.map (renCode inv))[p]! ^^^ 1
  rw [getElem!_map_nat _ _ _ (by omega), getElem!_map_nat _ _ _ (by omega)]
  refine ⟨fun e' => g1 (renCode_inj inv P Hinj (hP q hq) (hP p (by omega)) e'), fun e' => g2 ?_⟩
  rw [← renCode_xor] at e'
  exact renCode_inj inv P Hinj (hP q hq) (by rw [xor_one_div]; exact hP p (by omega)) e'

theorem isBlock_spec (coeffs lits : Array Nat) (d s : Nat) (h : isBlock coeffs lits = true) :
    BlockOn ⟨coeffs, lits, d, s⟩ 0 coeffs.size := by
  unfold isBlock at h
  split at h
  · exact isBlockDense_spec coeffs lits d s h
  · rename_i hk
    have hn := keepCodes_false hk
    split at h
    · rename_i ds inv hR
      obtain ⟨-, h2, h3⟩ := denseRename_spec lits ds inv hR
      exact BlockOn_renFrom coeffs lits ds inv d s hn h2 h3 (isBlockDense_spec coeffs ds d s h)
    · exact isBlockDense_spec coeffs lits d s h

theorem blockOf_splitInv (coeffs lits : Array Nat) (d : Nat) :
    SplitInv ⟨coeffs, lits, d, blockOf coeffs lits⟩ := by
  unfold blockOf
  split
  · rename_i h
    exact Or.inr (Or.inl ⟨rfl, isBlock_spec coeffs lits d _ h⟩)
  · exact Or.inl rfl

theorem toFConstr_inv (c : Constr) : FInv (toFConstr c) :=
  ⟨by show (c.terms.toArray.map (·.1)).size = (c.terms.toArray.map (encLit ·.2)).size; simp,
   blockOf_splitInv _ _ _⟩

/-! ### List-level blocks, the general normalizer -/

/-- A term list is a block: no zero coefficient, no repeated literal, no
complementary pair. -/
def IsBlkL (U : List Term) : Prop :=
  (∀ t ∈ U, t.1 ≠ 0) ∧ (U.map (·.2)).Pairwise (fun l l' => l' ≠ l ∧ l' ≠ l.negate)

theorem negate_negate (l : Sat.PB.Literal) : l.negate.negate = l := by cases l <;> rfl

theorem negate_ne (l : Sat.PB.Literal) : l.negate ≠ l := by
  cases l <;> simp [Sat.PB.Literal.negate]

theorem BlockOn_of_IsBlkL (cs ls : Array Nat) (d s : Nat) (h : IsBlkL (decA cs ls)) :
    BlockOn ⟨cs, ls, d, s⟩ 0 cs.size := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p _ hp => ?_, fun p q _ hpq hq => ?_⟩
  · have := h1 _ (List.getElem_mem (l := decA cs ls) (n := p) (by simpa using hp))
    simpa using this
  · have := List.pairwise_iff_getElem.mp h2 p q (by simp; omega) (by simpa using hq) hpq
    simp only [List.getElem_map, decA_getElem] at this
    refine ⟨fun e => this.1 (by rw [e]), fun e => this.2 (by rw [e, litOfCode_xor])⟩

theorem IsBlkL_append (U V : List Term) (hU : IsBlkL U) (hV : IsBlkL V)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, v.2 ≠ u.2 ∧ v.2 ≠ u.2.negate) : IsBlkL (U ++ V) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases List.mem_append.mp ht with h | h
    · exact hU.1 t h
    · exact hV.1 t h
  · rw [List.map_append, List.pairwise_append]
    refine ⟨hU.2, hV.2, fun a ha b hb => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact hUV u hu v hv

theorem IsBlkL_single (t : Term) (h : t.1 ≠ 0) : IsBlkL [t] :=
  ⟨fun u hu => by rw [List.mem_singleton] at hu; subst hu; exact h, by simp⟩

theorem le_sumOf (U : List Term) (t : Term) (ht : t ∈ U) : t.1 ≤ sumOf t.2 U := by
  induction U with
  | nil => simp at ht
  | cons u U ih =>
    rw [sumOf_cons]
    rcases List.mem_cons.mp ht with h | h
    · subst h; simp
    · have := ih h; split <;> omega

theorem noComp_global (U : List Term) (h : NoComp U) :
    ∀ x ∈ U.map (·.2), ∀ y ∈ U.map (·.2), y ≠ x.negate := by
  intro x hx y hy e
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hy
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact List.pairwise_iff_getElem.mp h i j hi hj hij (hji.trans e)
  · subst hij; exact negate_ne _ (hji.trans e).symm
  · have := List.pairwise_iff_getElem.mp h j i hj hi hij
    apply this; rw [hji, e, negate_negate]

theorem mergeFirst_blk (U : List Term) (hlv : ∀ t ∈ U, lv t = true) (hnc : NoComp U) :
    IsBlkL (mergeFirst U) := by
  rw [mergeFirst_char]
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((mem_dedup _ _).1 hl)
    have h1 := le_sumOf U u hu
    have h2 := hlv u hu
    simp only [lv, bne_iff_ne, ne_eq] at h2
    show sumOf u.2 U ≠ 0
    omega
  · rw [List.map_map]
    have hid : ((·.2) ∘ fun l => (sumOf l U, l)) = (id : Sat.PB.Literal → Sat.PB.Literal) := rfl
    rw [hid, List.map_id]
    refine (dedup_nodup _).imp_of_mem (fun {a b} ha hb hne => ⟨fun e => hne e.symm, ?_⟩)
    exact noComp_global U hnc a ((mem_dedup _ _).1 ha) b ((mem_dedup _ _).1 hb)

/-- When `normDense` reports a block, its output is a block. -/
theorem normDense_blk (cs ls : Array Nat) (deg L : Nat) (hL : ∀ k : Nat, ls[k]! < L)
    (hL1 : ∀ k : Nat, ls[k]! + 1 < L) (hb : (normDense cs ls deg L hL).2.2.2 = true) :
    IsBlkL (decA (normDense cs ls deg L hL).1 (normDense cs ls deg L hL).2.1) := by
  revert hb
  unfold normDense
  dsimp only
  obtain ⟨⟨hh1, hh2⟩, hNS⟩ := chains_spec ls cs.size L hL
  have hcomp : ∀ k, k < cs.size → ls[k]! ^^^ 1 < L := fun k _ => by
    have := xor_one_le ls[k]!; have := hL1 k; omega
  have hout := phaseB_spec ls (normChains ls cs.size L).2 cs.size L
    (normChains_next ls cs.size L hL) hNS hcomp _ cs
    (normChains ls cs.size L).1 deg 0 rfl rfl
    ⟨Nat.zero_le _, hh1, fun l hl => by
      obtain ⟨f1, f2, f3⟩ := hh2 l hl
      exact ⟨f1, f2, fun q hq e => absurd e (f3 q hq)⟩,
     fun p q hp => absurd hp (Nat.not_lt_zero _)⟩
  obtain ⟨o1, -, o3⟩ := hout
  split
  · intro h; simp at h
  · rename_i hnb
    intro _
    have hnb' : (normPhaseB ls (normChains ls cs.size L).2 cs.size
        (normChains_next ls cs.size L hL) cs
        (normChains ls cs.size L).1 deg 0 rfl).2.2 = false := by simpa using hnb
    obtain ⟨-, c2⟩ := phaseC_spec
      (normPhaseB ls (normChains ls cs.size L).2 cs.size
        (normChains_next ls cs.size L hL) cs
        (normChains ls cs.size L).1 deg 0 rfl).1 ls cs.size L o1 hL
    dsimp only
    rw [c2]
    exact mergeFirst_blk _ (filter_live_all _) (noComp_of_II _ ls cs.size o1 (o3 hnb'))

/-- A renaming that is injective on the variables of a block keeps it a block. -/
theorem IsBlkL_ren (h : Nat → Nat) (P : Nat → Prop) (Hinj : ∀ v w, P v → P w → h v = h w → v = w)
    (U : List Term) (hU : IsBlkL U) (hP : VarsIn P U) : IsBlkL (U.map (termRen h)) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hU.1 u hu
  · rw [List.map_map]
    have e : ((·.2) ∘ termRen h) = (litRen h ∘ (·.2) : Term → Sat.PB.Literal) := rfl
    rw [e, ← List.map_map, List.pairwise_map]
    refine hU.2.imp_of_mem (fun {a b} ha hb hab => ?_)
    obtain ⟨ua, hua, rfl⟩ := List.mem_map.mp ha
    obtain ⟨ub, hub, rfl⟩ := List.mem_map.mp hb
    have hi : ∀ x y : Term, x ∈ U → y ∈ U → h x.2.var = h y.2.var → x.2.var = y.2.var :=
      fun x y hx hy => Hinj _ _ (hP x hx) (hP y hy)
    refine ⟨fun e' => hab.1 ((litRen_eq_iff h (hi ub ua hub hua)).mp e'), fun e' => hab.2 ?_⟩
    rw [← litRen_negate] at e'
    refine (litRen_eq_iff h ?_).mp e'
    rw [negate_var]
    exact hi ub ua hub hua

/-- When `normalizeArraysCore` reports a block, its output is a block. -/
theorem normalizeArraysCore_blk (coeffs lits : Array Nat) (deg : Nat)
    (_hs : coeffs.size = lits.size) (hb : (normalizeArraysCore coeffs lits deg).2.2.2 = true) :
    IsBlkL (decA (normalizeArraysCore coeffs lits deg).1
      (normalizeArraysCore coeffs lits deg).2.1) := by
  obtain ⟨hA1, hA2⟩ := phaseA_spec coeffs lits
  have hmax := normPhaseA_maxLit coeffs lits
  revert hb
  unfold normalizeArraysCore
  split
  rename_i cs ls maxLit hA
  rw [hA] at hA1 hA2 hmax
  simp only at hA1 hA2 hmax
  dsimp only
  split
  · exact normDense_blk cs ls deg (maxLit + 2) _ (fun k => by have := hmax k; omega)
  · split
    · rename_i ds inv hR
      split
      · rename_i hid
        intro _
        have hd := denseRename_distinct ls ds inv hR hid
        refine ⟨fun t ht => ?_, ?_⟩
        · rw [hA2] at ht
          have := filter_live_all _ t ht
          simpa [lv] using this
        · rw [List.pairwise_iff_getElem]
          intro p r hp hr hpr
          simp only [List.length_map, decA_length] at hp hr
          simp only [List.getElem_map, decA_getElem]
          refine ⟨fun e => hd p r hpr (by omega) ?_, fun e => hd p r hpr (by omega) ?_⟩
          · rw [litOfCode_inj e]
          · rw [← litOfCode_xor] at e
            rw [litOfCode_inj e, xor_one_div]
      have hB := denseRename_bound ls ds inv hR
      obtain ⟨hds, -, -⟩ := denseRename_spec ls ds inv hR
      have hL1 : ∀ k : Nat, ds[k]! + 1 < 2 * ls.size + 3 := fun k => by have := hB k; omega
      obtain ⟨e1, e2, -⟩ := normDense_eq cs ds deg (2 * ls.size + 3) _ hL1
        (by rw [hds]; exact hA1)
      have hblk := normDense_blk cs ds deg (2 * ls.size + 3)
        (fun k => Nat.lt_succ_of_lt (denseRename_bound ls ds inv hR k)) hL1
      obtain ⟨-, hinj, hvars⟩ := denseRename_dec cs ls ds inv hA1 hR
      generalize normDense cs ds deg (2 * ls.size + 3) _ = r at e1 e2 hblk
      obtain ⟨outC, outD, d', b⟩ := r
      simp only at e1 e2 hblk ⊢
      intro hbt
      rw [decA_mapRen _ _ _ (Nat.le_of_eq e1)]
      apply IsBlkL_ren _ _ hinj _ (hblk hbt)
      rw [e2]
      exact R_vars _ _ _ deg rfl hvars
    · intro h; simp at h

/-! ### Negation -/

theorem fun_negate_eq :
    (fun (x : Term) => match x with | (a, l) => (a, l.negate)) = fun t => (t.1, t.2.negate) := by
  funext x; obtain ⟨a, l⟩ := x; rfl

theorem negateWith_eq (c : FConstr) (hwf : FWF c) :
    fromFConstr (c.negateWith c.coeffSum) = (fromFConstr c).negate := by
  unfold FConstr.negateWith Sat.PB.Constr.negate
  rw [fromFConstr_mk, coeffSum_eq, fromFConstr_dec c]
  simp only [Sat.PB.Constr.mk.injEq, and_true]
  rw [decA_negL _ _ hwf, fun_negate_eq]

theorem negateWith_inv (c : FConstr) (cs : Nat) (h : FInv c) : FInv (c.negateWith cs) :=
  ⟨by show c.coeffs.size = (c.lits.map _).size; rw [Array.size_map]; exact h.1,
   SplitInv_negL c h.1 _ h.2⟩

theorem negate_eq (c : FConstr) (hwf : FWF c) :
    fromFConstr c.negate = (fromFConstr c).negate := negateWith_eq c hwf

theorem rupNegateWith_eq (nf : FConstr) (hwf : FWF nf) :
    fromFConstr (rupNegateWith nf) =
      if (fromFConstr nf).degree ≤ (fromFConstr nf).coeffSum then (fromFConstr nf).negate
      else ⟨(fromFConstr nf).negate.terms, 0⟩ := by
  unfold rupNegateWith
  dsimp only
  rw [← coeffSum_eq, fromFConstr_degree]
  split
  · exact negateWith_eq nf hwf
  · rw [← negateWith_eq nf hwf]
    unfold FConstr.negateWith
    rw [fromFConstr_mk, fromFConstr_mk]

theorem rupNegateWith_inv (nf : FConstr) (h : FInv nf) : FInv (rupNegateWith nf) := by
  unfold rupNegateWith
  dsimp only
  split
  · exact negateWith_inv nf _ h
  · exact ⟨by show nf.coeffs.size = (nf.lits.map _).size; rw [Array.size_map]; exact h.1,
      SplitInv_negL nf h.1 _ h.2⟩

/-! ### Addition -/

theorem getElem!_append_nat (a b : Array Nat) (i : Nat) :
    (a ++ b)[i]! = if i < a.size then a[i]! else b[i - a.size]! := by
  rw [natArr_getElem!_eq, Array.getElem?_append]
  split
  · rw [natArr_getElem!_eq]
  · rw [natArr_getElem!_eq]

theorem decA_append (c1 c2 l1 l2 : Array Nat) (h : c1.size = l1.size) :
    decA (c1 ++ c2) (l1 ++ l2) = decA c1 l1 ++ decA c2 l2 := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    rw [decA_getElem, List.getElem_append]
    simp only [decA_length] at h1
    split
    · rename_i hk
      simp only [decA_length] at hk
      rw [decA_getElem, getElem!_append_nat, getElem!_append_nat, ite_eq_left hk, ite_eq_left (by omega)]
    · rename_i hk
      simp only [decA_length] at hk
      rw [decA_getElem, getElem!_append_nat, getElem!_append_nat, ite_eq_right hk, ite_eq_right (by omega)]
      simp only [decA_length, h]

theorem addFConstrs_eq (c1 c2 : FConstr) (h1 : FWF c1) :
    fromFConstr (addFConstrs c1 c2) = addConstrs (fromFConstr c1) (fromFConstr c2) := by
  unfold addFConstrs addConstrs
  rw [fromFConstr_mk, fromFConstr_dec c1, fromFConstr_dec c2, decA_append _ _ _ _ h1]

theorem addFConstrs_inv (c1 c2 : FConstr) (h1 : FInv c1) (h2 : FInv c2) :
    FInv (addFConstrs c1 c2) := by
  have w1 : c1.coeffs.size = c1.lits.size := h1.1
  have w2 : c2.coeffs.size = c2.lits.size := h2.1
  refine ⟨by show (c1.coeffs ++ c2.coeffs).size = (c1.lits ++ c2.lits).size; simp [w1, w2], ?_⟩
  unfold addFConstrs
  dsimp only
  split
  · rename_i hn1
    have e1 : c1.coeffs = #[] := Array.eq_empty_of_size_eq_zero (by simpa using hn1)
    have e2 : c1.lits = #[] := Array.eq_empty_of_size_eq_zero (by rw [← w1]; simpa using hn1)
    rw [e1, e2, Array.empty_append, Array.empty_append]
    exact SplitInv_transfer rfl rfl (fun _ _ _ hb => BlockOn_congr rfl rfl hb) h2.2
  · rename_i hn1
    split
    · rename_i hn2
      have e1 : c2.coeffs = #[] := Array.eq_empty_of_size_eq_zero (by simpa using hn2)
      have e2 : c2.lits = #[] := Array.eq_empty_of_size_eq_zero (by rw [← w2]; simpa using hn2)
      rw [e1, e2, Array.append_empty, Array.append_empty]
      exact SplitInv_transfer rfl rfl (fun _ _ _ hb => BlockOn_congr rfl rfl hb) h1.2
    · rename_i hn2
      split
      · rename_i hb
        simp only [Bool.and_eq_true, beq_iff_eq] at hb hn1 hn2
        obtain ⟨hb1, hb2⟩ := hb
        have B1 : BlockOn c1 0 c1.coeffs.size := by
          rcases h1.2 with h | h | h
          · omega
          · exact h.2
          · omega
        have B2 : BlockOn c2 0 c2.coeffs.size := by
          rcases h2.2 with h | h | h
          · omega
          · exact h.2
          · omega
        refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
        · show 0 < c1.coeffs.size; omega
        · show c1.coeffs.size < (c1.coeffs ++ c2.coeffs).size; simp; omega
        · show BlockOn ⟨c1.coeffs ++ c2.coeffs, c1.lits ++ c2.lits, _, _⟩ 0 c1.coeffs.size
          refine ⟨fun p _ hp => ?_, fun p q _ hpq hq => ?_⟩
          · show (c1.coeffs ++ c2.coeffs)[p]! ≠ 0
            rw [getElem!_append_nat, ite_eq_left hp]
            exact B1.1 p (Nat.zero_le _) hp
          · show (c1.lits ++ c2.lits)[q]! ≠ (c1.lits ++ c2.lits)[p]! ∧
              (c1.lits ++ c2.lits)[q]! ≠ (c1.lits ++ c2.lits)[p]! ^^^ 1
            rw [getElem!_append_nat, getElem!_append_nat, ite_eq_left (by omega), ite_eq_left (by omega)]
            exact B1.2 p q (Nat.zero_le _) hpq hq
        · show BlockOn ⟨c1.coeffs ++ c2.coeffs, c1.lits ++ c2.lits, _, _⟩ c1.coeffs.size
            (c1.coeffs ++ c2.coeffs).size
          refine ⟨fun p hp1 hp2 => ?_, fun p q hp hpq hq => ?_⟩
          · show (c1.coeffs ++ c2.coeffs)[p]! ≠ 0
            simp only [Array.size_append] at hp2
            rw [getElem!_append_nat, ite_eq_right (by omega)]
            exact B2.1 (p - c1.coeffs.size) (Nat.zero_le _) (by omega)
          · show (c1.lits ++ c2.lits)[q]! ≠ (c1.lits ++ c2.lits)[p]! ∧
              (c1.lits ++ c2.lits)[q]! ≠ (c1.lits ++ c2.lits)[p]! ^^^ 1
            simp only [Array.size_append] at hq
            rw [getElem!_append_nat, getElem!_append_nat, ite_eq_right (by omega), ite_eq_right (by omega)]
            exact B2.2 (p - c1.lits.size) (q - c1.lits.size) (Nat.zero_le _) (by omega) (by omega)
      · exact Or.inl rfl

/-! ### Multiplication, division, saturation, degree lowering, literal axiom -/

theorem mulFConstr_eq (c : FConstr) (k : Nat) :
    fromFConstr (mulFConstr c k) = mulConstr (fromFConstr c) k := by
  unfold mulFConstr mulConstr
  rw [fromFConstr_mk, fromFConstr_dec c, decA_mapC]

theorem mulFConstr_inv (c : FConstr) (k : Nat) (h : FInv c) : FInv (mulFConstr c k) := by
  refine ⟨by show (c.coeffs.map _).size = c.lits.size; rw [Array.size_map]; exact h.1, ?_⟩
  unfold mulFConstr
  split
  · exact Or.inl rfl
  · rename_i hk
    have hk' : k ≠ 0 := by simpa using hk
    exact SplitInv_mapC c _ (fun a ha => Nat.mul_ne_zero hk' ha) _ h.2

theorem divFConstr_eq (c : FConstr) (k : Nat) :
    fromFConstr (divFConstr c k) = divConstr (fromFConstr c) k := by
  unfold divFConstr divConstr
  rw [fromFConstr_mk, fromFConstr_dec c, decA_mapC]

theorem ceilDiv_ne_zero (a k : Nat) (ha : a ≠ 0) (hk : k ≠ 0) : Sat.PB.ceilDiv a k ≠ 0 := by
  unfold Sat.PB.ceilDiv
  intro h
  rw [Nat.div_eq_zero_iff] at h
  omega

theorem divFConstr_inv (c : FConstr) (k : Nat) (h : FInv c) : FInv (divFConstr c k) := by
  refine ⟨by show (c.coeffs.map _).size = c.lits.size; rw [Array.size_map]; exact h.1, ?_⟩
  unfold divFConstr
  split
  · exact Or.inl rfl
  · rename_i hk
    have hk' : k ≠ 0 := by simpa using hk
    exact SplitInv_mapC c _ (fun a ha => ceilDiv_ne_zero a k ha hk') _ h.2

theorem saturateFConstr_eq (c : FConstr) :
    fromFConstr (saturateFConstr c) = saturateConstr (fromFConstr c) := by
  unfold saturateFConstr saturateConstr
  rw [fromFConstr_mk, fromFConstr_dec c, decA_mapC]

theorem saturateFConstr_inv (c : FConstr) (h : FInv c) : FInv (saturateFConstr c) := by
  refine ⟨by show (c.coeffs.map _).size = c.lits.size; rw [Array.size_map]; exact h.1, ?_⟩
  unfold saturateFConstr
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hd
    have hd' : c.degree ≠ 0 := by simpa using hd
    exact SplitInv_mapC c _ (fun a ha => by omega) _ h.2

theorem lowerRhs_eq (c : FConstr) (k : Nat) :
    fromFConstr { c with degree := c.degree - k } =
      ⟨(fromFConstr c).terms, (fromFConstr c).degree - k⟩ := by
  rw [fromFConstr_dec, fromFConstr_dec c]

theorem lowerRhs_inv (c : FConstr) (k : Nat) (h : FInv c) :
    FInv { c with degree := c.degree - k } :=
  ⟨h.1, SplitInv_degree c _ h.2⟩

theorem litAxiomF_eq (l : Sat.PB.Literal) :
    fromFConstr ⟨#[1], #[encLit l], 0, 1⟩ = ⟨[(1, l)], 0⟩ := by
  rw [fromFConstr_mk]
  simp [decA, litOfCode_litCode]

theorem litAxiomF_inv (l : Sat.PB.Literal) : FInv ⟨#[1], #[encLit l], 0, 1⟩ :=
  ⟨rfl, Or.inr (Or.inl ⟨rfl, fun p _ hp => by
    have : p = 0 := by simp at hp; omega
    subst this; simp, fun p q _ hpq hq => by simp at hq; omega⟩)⟩

/-! ### Two-block normalization -/

theorem normalizeGeneralF_inv (c : FConstr) (hwf : FWF c) : FInv (normalizeGeneralF c) := by
  obtain ⟨e1, -, -⟩ := normalizeArraysCore_eq c.coeffs c.lits c.degree hwf
  have hb := normalizeArraysCore_blk c.coeffs c.lits c.degree hwf
  unfold normalizeGeneralF
  generalize normalizeArraysCore c.coeffs c.lits c.degree = r at e1 hb ⊢
  obtain ⟨cs, ls, d, b⟩ := r
  simp only at e1 hb ⊢
  refine ⟨e1, ?_⟩
  split
  · rename_i hbt
    exact Or.inr (Or.inl ⟨rfl, BlockOn_of_IsBlkL cs ls _ _ (hb hbt)⟩)
  · exact blockOf_splitInv cs ls d

/-- Loop invariant of `normalizeTwoBlocks` for the block flag: no early
return so far, the output is a block of first-block literals, and a live
remaining second-block term neither repeats nor complements an output
literal. -/
def TB2Inv (c : FConstr) (k : Nat) (st : TBState) : Prop :=
  st.fst = none ∧ st.2.2.2.1.size = st.2.2.2.2.size ∧ st.2.1.size = c.coeffs.size - c.split ∧
  IsBlkL (decA st.2.2.2.1 st.2.2.2.2) ∧
  (∀ t ∈ decA st.2.2.2.1 st.2.2.2.2, ∃ p, p < k ∧ t.2 = litOfCode c.lits[p]!) ∧
  (∀ q, c.split ≤ q → q < c.coeffs.size → st.2.1[q - c.split]! ≠ 0 →
     ∀ t ∈ decA st.2.2.2.1 st.2.2.2.2, litOfCode c.lits[q]! ≠ t.2 ∧
       litOfCode c.lits[q]! ≠ t.2.negate)

theorem litOfCode_ne_of {a b : Nat} (h : a ≠ b) : litOfCode a ≠ litOfCode b :=
  fun e => h (litOfCode_inj e)

/-- The two-block merge with any lookup that answers for the literals it
asks for gives a well-formed constraint with a truthful block flag. -/
theorem twoBlocksLook_inv (look : Nat → Nat) (c : FConstr) (hwf : FWF c)
    (_h0 : 0 < c.split) (h1 : c.split < c.coeffs.size) (hb1 : BlockOn c 0 c.split)
    (hb2 : BlockOn c c.split c.coeffs.size) (hI : LookSpec c look) :
    FInv (normalizeTwoBlocksLook look c) := by
  have hwf' : c.coeffs.size = c.lits.size := hwf
  have hgen := normalizeGeneralF_inv c hwf
  unfold normalizeTwoBlocksLook
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  have hR0 := tb_rem0 c
  generalize List.foldl (fun (r : Array Nat) j => r.push c.coeffs[j]!)
    (Array.mkEmpty (c.coeffs.size - c.split))
    (List.range' c.split (c.coeffs.size - c.split)) = rem0 at hR0 ⊢
  generalize hr : forIn (m := Id) (List.range' 0 c.split) _ _ = r
  have H : r.fst = some (normalizeGeneralF c) ∨ TB2Inv c c.split r := by
    rw [← hr]
    refine forIn_range'_done0 (TB2Inv c) (fun d => d.fst = some (normalizeGeneralF c)) _ _ _
      ?_ ?_
    · refine ⟨rfl, by simp [Array.mkEmpty], hR0.1, ⟨by simp [decA, Array.mkEmpty],
        by simp [decA, Array.mkEmpty]⟩, by simp [decA, Array.mkEmpty],
        fun q _ _ _ t ht => by simp [decA, Array.mkEmpty] at ht⟩
    · intro k st hk hP
      obtain ⟨hnone, Po1, Prs, PB, Pl, Pr⟩ := hP
      rcases st with ⟨fst, rem, deg, outC, outL⟩
      simp only at hnone Po1 Prs PB Pl Pr
      subst hnone
      have hak : c.coeffs[k]! ≠ 0 := hb1.1 k (Nat.zero_le _) hk
      -- a new output literal `lits[k]` is compatible with the old outputs
      have hnew : ∀ u ∈ decA outC outL, litOfCode c.lits[k]! ≠ u.2 ∧
          litOfCode c.lits[k]! ≠ u.2.negate := by
        intro u hu
        obtain ⟨p, hp, hpu⟩ := Pl u hu
        obtain ⟨g1, g2⟩ := blk_ne hb1 (Nat.zero_le _) (by omega : p < c.split) (Nat.zero_le _) hk
          (by omega : p ≠ k)
        rw [hpu, ← litOfCode_xor]
        exact ⟨litOfCode_ne_of g1, litOfCode_ne_of g2⟩
      have hpush : ∀ (a : Nat), a ≠ 0 → IsBlkL (decA (outC.push a) (outL.push c.lits[k]!)) ∧
          ∀ t ∈ decA (outC.push a) (outL.push c.lits[k]!), ∃ p, p < k + 1 ∧
            t.2 = litOfCode c.lits[p]! := by
        intro a ha
        rw [decA_push _ _ _ _ Po1]
        refine ⟨IsBlkL_append _ _ PB (IsBlkL_single _ ha) (fun u hu v hv => ?_), fun t ht => ?_⟩
        · simp only [List.mem_singleton] at hv; subst hv; exact hnew u hu
        · rcases List.mem_append.mp ht with h | h
          · obtain ⟨p, hp, e⟩ := Pl t h; exact ⟨p, by omega, e⟩
          · simp only [List.mem_singleton] at h; subst h; exact ⟨k, by omega, rfl⟩
      -- the positions of the literal and of its complement in the second block
      have hidxC : ∀ q, c.split ≤ q → q < c.coeffs.size → c.lits[q]! = c.lits[k]! ^^^ 1 →
          look (c.lits[k]! ^^^ 1) = q := fun q h1 h2 h3 => look_unique (hI k hk).2 hb2 h1 h2 h3
      have hidxL : ∀ q, c.split ≤ q → q < c.coeffs.size → c.lits[q]! = c.lits[k]! →
          look (c.lits[k]!) = q := fun q h1 h2 h3 => look_unique (hI k hk).1 hb2 h1 h2 h3
      have hidx1 : look (c.lits[k]! ^^^ 1) = c.coeffs.size ∨
          (c.split ≤ look (c.lits[k]! ^^^ 1) ∧ look (c.lits[k]! ^^^ 1) < c.coeffs.size) := by
        rcases (hI k hk).2 with ⟨h, -⟩ | ⟨h1, h2, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩
      have hidx0 : look (c.lits[k]!) = c.coeffs.size ∨
          (c.split ≤ look (c.lits[k]!) ∧ look (c.lits[k]!) < c.coeffs.size) := by
        rcases (hI k hk).1 with ⟨h, -⟩ | ⟨h1, h2, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩
      have hne01 : look (c.lits[k]!) ≠ look (c.lits[k]! ^^^ 1) ∨ look (c.lits[k]!) = c.coeffs.size := by
        rcases hidx0 with h | ⟨-, h2⟩
        · exact Or.inr h
        · left; intro e
          rcases (hI k hk).1 with ⟨h, -⟩ | ⟨-, -, h3⟩
          · omega
          · rcases (hI k hk).2 with ⟨h', -⟩ | ⟨-, -, h3'⟩
            · omega
            · rw [e] at h3; rw [h3] at h3'; exact xor_one_ne _ h3'.symm
      have stepNo : ∀ (deg' : Nat) (rem' : Array Nat), rem'.size = rem.size →
          (∀ x : Nat, rem'[x]! ≠ 0 → rem[x]! ≠ 0) → TB2Inv c (k + 1) ⟨none, rem', deg', outC, outL⟩ := by
        intro deg' rem' hs hle
        refine ⟨rfl, Po1, by simp only; omega, PB, fun t ht => ?_, fun q hq1 hq2 hq t ht =>
          Pr q hq1 hq2 (hle _ hq) t ht⟩
        obtain ⟨p, hp, e⟩ := Pl t ht; exact ⟨p, by omega, e⟩
      have stepPush : ∀ (deg' a' : Nat) (rem' : Array Nat), a' ≠ 0 → rem'.size = rem.size →
          (∀ x : Nat, rem'[x]! ≠ 0 → rem[x]! ≠ 0) →
          (∀ q, c.split ≤ q → q < c.coeffs.size → rem'[q - c.split]! ≠ 0 →
            c.lits[q]! ≠ c.lits[k]! ∧ c.lits[q]! ≠ c.lits[k]! ^^^ 1) →
          TB2Inv c (k + 1) ⟨none, rem', deg', outC.push a', outL.push c.lits[k]!⟩ := by
        intro deg' a' rem' ha' hs hle hq'
        obtain ⟨hp1, hp2⟩ := hpush a' ha'
        refine ⟨rfl, by simp [Po1], by simp only; omega, hp1, hp2, fun q hq1 hq2 hq t ht => ?_⟩
        simp only at ht hq
        rw [decA_push _ _ _ _ Po1] at ht
        rcases List.mem_append.mp ht with h | h
        · exact Pr q hq1 hq2 (hle _ hq) t h
        · simp only [List.mem_singleton] at h; subst h
          obtain ⟨g1, g2⟩ := hq' q hq1 hq2 hq
          refine ⟨litOfCode_ne_of g1, ?_⟩
          simp only
          rw [← litOfCode_xor]; exact litOfCode_ne_of g2
      dsimp only
      split
      · rename_i hA
        have hA' : look (c.lits[k]! ^^^ 1) ≠ c.coeffs.size := by simpa using hA
        obtain ⟨hj1, hj2⟩ := hidx1.resolve_left hA'
        generalize hJ : look (c.lits[k]! ^^^ 1) = j at hj1 hj2 hidxC hne01 ⊢
        split
        · left; exact ⟨_, rfl, rfl⟩
        · rename_i hnb
          right; refine ⟨_, rfl, ?_⟩
          have hjr : j - c.split < rem.size := by omega
          have hrem1 : ∀ x : Nat, (rem.set! (j - c.split) (rem[j - c.split]! -
              min c.coeffs[k]! rem[j - c.split]!))[x]! ≠ 0 → rem[x]! ≠ 0 := by
            intro x hx
            rw [natArr_getElem!_set!] at hx
            split at hx
            · rename_i he; rw [← he.1]; omega
            · exact hx
          split
          · rename_i hpos
            have hb0 : rem[j - c.split]! - min c.coeffs[k]! rem[j - c.split]! = 0 := by omega
            have hrem1j : (rem.set! (j - c.split) (rem[j - c.split]! -
                min c.coeffs[k]! rem[j - c.split]!))[j - c.split]! = 0 := by
              rw [natArr_getElem!_set!, ite_eq_left ⟨rfl, hjr⟩, hb0]
            split
            · rename_i hMg
              have hMg' : look (c.lits[k]!) ≠ c.coeffs.size := by simpa using hMg
              obtain ⟨hj1', hj2'⟩ := hidx0.resolve_left hMg'
              generalize hJ' : look (c.lits[k]!) = j' at hj1' hj2' hidxL hne01 ⊢
              apply stepPush _ _ _ (by omega) (by simp)
              · intro x hx
                rw [natArr_getElem!_set!] at hx
                split at hx
                · exact absurd rfl hx
                · exact hrem1 x hx
              · intro q hq1 hq2 hq
                refine ⟨fun e => ?_, fun e => ?_⟩
                · have := hidxL q hq1 hq2 e; subst this
                  rw [natArr_getElem!_set!, ite_eq_left ⟨rfl, by simp; omega⟩] at hq
                  exact hq rfl
                · have := hidxC q hq1 hq2 e; subst this
                  rw [natArr_getElem!_set!] at hq
                  split at hq
                  · exact hq rfl
                  · exact hq hrem1j
            · rename_i hMg
              have hMg' : look (c.lits[k]!) = c.coeffs.size := by simpa using hMg
              apply stepPush _ _ _ (by omega) (by simp) hrem1
              intro q hq1 hq2 hq
              refine ⟨fun e => ?_, fun e => ?_⟩
              · have := hidxL q hq1 hq2 e; omega
              · have := hidxC q hq1 hq2 e; subst this
                exact hq hrem1j
          · exact stepNo _ _ (by simp) hrem1
      · rename_i hB
        have hB' : look (c.lits[k]! ^^^ 1) = c.coeffs.size := by simpa using hB
        have hnoc : ∀ q, c.split ≤ q → q < c.coeffs.size → c.lits[q]! ≠ c.lits[k]! ^^^ 1 :=
          fun q hq1 hq2 e => by have := hidxC q hq1 hq2 e; omega
        right; refine ⟨_, rfl, ?_⟩
        split
        · split
          · rename_i _ hMg
            have hMg' : look (c.lits[k]!) ≠ c.coeffs.size := by simpa using hMg
            obtain ⟨hj1', hj2'⟩ := hidx0.resolve_left hMg'
            generalize hJ' : look (c.lits[k]!) = j' at hj1' hj2' hidxL hne01 ⊢
            apply stepPush _ _ _ (by omega) (by simp)
            · intro x hx
              rw [natArr_getElem!_set!] at hx
              split at hx
              · exact absurd rfl hx
              · exact hx
            · intro q hq1 hq2 hq
              refine ⟨fun e => ?_, hnoc q hq1 hq2⟩
              have := hidxL q hq1 hq2 e; subst this
              rw [natArr_getElem!_set!, ite_eq_left ⟨rfl, by omega⟩] at hq
              exact hq rfl
          · rename_i _ hMg
            have hMg' : look (c.lits[k]!) = c.coeffs.size := by simpa using hMg
            apply stepPush _ _ _ hak rfl (fun _ h => h)
            intro q hq1 hq2 _
            exact ⟨fun e => by have := hidxL q hq1 hq2 e; omega, hnoc q hq1 hq2⟩
        · exact stepNo _ _ rfl (fun _ h => h)
  rcases H with hd | hP
  · have hd' : (Id.run r).fst = some (normalizeGeneralF c) := hd
    simp only [Id.run_bind, hd']
    exact hgen
  · obtain ⟨hnone, Po1, Prs, PB, -, Pr⟩ := hP
    have hnone' : (Id.run r).fst = none := hnone
    simp only [Id.run_bind, hnone', Id.run_pure]
    unfold Id.run
    obtain ⟨f1, f2⟩ := final_fold r.2.1 c.lits r.2.2.2.1 r.2.2.2.2 c.split c.coeffs.size
      (by omega) Po1
    generalize List.foldl _ (⟨r.2.2.2.1, r.2.2.2.2⟩ : Array Nat × Array Nat) (List.range' c.split (c.coeffs.size - c.split))
      = out at f1 f2 ⊢
    refine ⟨f1, Or.inr (Or.inl ⟨rfl, BlockOn_of_IsBlkL _ _ _ _ ?_⟩)⟩
    rw [f2]
    refine IsBlkL_append _ _ PB ?_ ?_
    · refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
        simp only [List.mem_filter, decide_eq_true_eq] at hj
        exact Nat.ne_of_gt hj.2
      · rw [List.map_map, List.pairwise_map]
        refine ((List.pairwise_lt_range' (s := c.split) (n := c.coeffs.size - c.split)).filter
          _).imp_of_mem ?_
        intro a b ha hb hab
        simp only [List.mem_filter, List.mem_range'_1] at ha hb
        obtain ⟨g1, g2⟩ := hb2.2 a b (by omega) hab (by omega)
        simp only [Function.comp]
        exact ⟨litOfCode_ne_of g1, by rw [← litOfCode_xor]; exact litOfCode_ne_of g2⟩
    · intro u hu v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_range'_1] at hj
      exact Pr j (by omega) (by omega) (by omega) u hu

theorem twoBlocksWith_inv (sp : Unit → FConstr) (c : FConstr) (hwf : FWF c)
    (_h0 : 0 < c.split) (h1 : c.split < c.coeffs.size) (hb1 : BlockOn c 0 c.split)
    (hb2 : BlockOn c c.split c.coeffs.size) (hsp : FInv (sp ())) :
    FInv (normalizeTwoBlocksWith sp c) := by
  unfold normalizeTwoBlocksWith
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  have hMb : ∀ k, k < c.coeffs.size → c.lits[k]! ≤
      List.foldl (fun (b : Nat) a => if c.lits[a]! > b then c.lits[a]! else b) 0
        (List.range' 0 c.coeffs.size) := fun k hk => (tb_maxLit c k).resolve_right (by omega)
  generalize List.foldl (fun (b : Nat) a => if c.lits[a]! > b then c.lits[a]! else b) 0
    (List.range' 0 c.coeffs.size) = M at hMb ⊢
  split
  · exact hsp
  · have hI := tb_idx c (M + 2) (fun k hk => by have := hMb k hk; omega) (by omega)
    generalize List.foldl (fun (r : Array Nat) j => r.set! c.lits[j]! j)
      (Array.replicate (M + 2) c.coeffs.size)
      (List.range' c.split (c.coeffs.size - c.split)) = idx at hI ⊢
    exact twoBlocksLook_inv _ c hwf _h0 h1 hb1 hb2
      (idx_lookSpec c (M + 2) idx hI (fun k hk => by have := hMb k (by omega); omega))

theorem twoBlocksDense_inv (c : FConstr) (hwf : FWF c) (h0 : 0 < c.split)
    (h1 : c.split < c.coeffs.size) (hb1 : BlockOn c 0 c.split)
    (hb2 : BlockOn c c.split c.coeffs.size) : FInv (normalizeTwoBlocksDense c) :=
  twoBlocksWith_inv _ c hwf h0 h1 hb1 hb2 (normalizeGeneralF_inv c hwf)

/-! ### Two-block normalization on renamed literal codes -/

/-- The facts behind the renaming branch of `normalizeTwoBlocks`: the dense
two-block merge on the renamed constraint gives `R` of the renamed terms,
has arrays of equal size and a truthful flag, and its variables are renamed
ones. -/
theorem twoBlocks_ren (c : FConstr) (hwf : FWF c) (h0 : 0 < c.split)
    (h1 : c.split < c.coeffs.size) (hb1 : BlockOn c 0 c.split)
    (hb2 : BlockOn c c.split c.coeffs.size) (ds inv : Array Nat)
    (hR : PBCatcher.denseRename c.lits = some (ds, inv)) :
    let r := normalizeTwoBlocksDense { c with lits := ds }
    fromFConstr r = R (decA c.coeffs ds) c.degree ∧ FInv r ∧
    VarsIn (fun v => ∃ p, p < c.lits.size ∧ ds[p]! / 2 = v) (decA r.coeffs r.lits) := by
  have hn : c.coeffs.size = c.lits.size := hwf
  obtain ⟨hds, h2, -⟩ := denseRename_spec c.lits ds inv hR
  obtain ⟨-, -, hvars⟩ := denseRename_dec c.coeffs c.lits ds inv hn hR
  have hwf' : FWF { c with lits := ds } := by
    show c.coeffs.size = ds.size; omega
  have hren : ∀ p, p < c.coeffs.size → renCode inv ds[p]! = c.lits[p]! :=
    fun p hp => h2 p (by omega)
  have hb1' := BlockOn_renTo c ds inv (fun p hp => hren p (by omega)) hb1
  have hb2' := BlockOn_renTo c ds inv hren hb2
  have e := twoBlocksDense_eq { c with lits := ds } hwf' h0 h1 hb1' hb2'
  have hinv := twoBlocksDense_inv { c with lits := ds } hwf' h0 h1 hb1' hb2'
  rw [normalizeConstr_eq_R, fromFConstr_dec { c with lits := ds }] at e
  refine ⟨e, hinv, ?_⟩
  have e2 : decA (normalizeTwoBlocksDense { c with lits := ds }).coeffs
      (normalizeTwoBlocksDense { c with lits := ds }).lits = (R (decA c.coeffs ds) c.degree).terms := by
    rw [← e, fromFConstr_dec]
  rw [e2]
  exact R_vars _ _ _ _ rfl hvars

theorem twoBlocks_eq (c : FConstr) (hwf : FWF c) (h0 : 0 < c.split)
    (h1 : c.split < c.coeffs.size) (hb1 : BlockOn c 0 c.split)
    (hb2 : BlockOn c c.split c.coeffs.size) :
    fromFConstr (normalizeTwoBlocks c) = normalizeConstr (fromFConstr c) := by
  unfold normalizeTwoBlocks
  refine twoBlocksWith_eq _ c hwf h0 h1 hb1 hb2 ?_
  show fromFConstr (normalizeTwoBlocksSparse c) = _
  unfold normalizeTwoBlocksSparse
  split
  · exact twoBlocksLook_eq _ c hwf h0 h1 hb1 hb2 (twoScan_lookSpec c)
  split
  · rename_i ds inv hR
    have hn : c.coeffs.size = c.lits.size := hwf
    obtain ⟨hdec, hinj, hvars⟩ := denseRename_dec c.coeffs c.lits ds inv hn hR
    obtain ⟨e, hinv, -⟩ := twoBlocks_ren c hwf h0 h1 hb1 hb2 ds inv hR
    generalize normalizeTwoBlocksDense { c with lits := ds } = r at e hinv
    have hwr : r.coeffs.size = r.lits.size := hinv.1
    rw [normalizeConstr_eq_R, fromFConstr_dec c, hdec,
      R_ren (fun k => inv[k]!) _ hinj _ _ c.degree rfl hvars, ← e, fromFConstr_dec,
      fromFConstr_dec]
    show (⟨decA r.coeffs (r.lits.map (renCode inv)), r.degree⟩ : Constr) = _
    rw [decA_mapRen _ _ _ (Nat.le_of_eq hwr)]
  · exact normalizeGeneralF_eq c hwf

theorem twoBlocks_inv (c : FConstr) (hwf : FWF c) (h0 : 0 < c.split)
    (h1 : c.split < c.coeffs.size) (hb1 : BlockOn c 0 c.split)
    (hb2 : BlockOn c c.split c.coeffs.size) : FInv (normalizeTwoBlocks c) := by
  unfold normalizeTwoBlocks
  refine twoBlocksWith_inv _ c hwf h0 h1 hb1 hb2 ?_
  show FInv (normalizeTwoBlocksSparse c)
  unfold normalizeTwoBlocksSparse
  split
  · exact twoBlocksLook_inv _ c hwf h0 h1 hb1 hb2 (twoScan_lookSpec c)
  split
  · rename_i ds inv hR
    have hn : c.coeffs.size = c.lits.size := hwf
    obtain ⟨-, hinj, -⟩ := denseRename_dec c.coeffs c.lits ds inv hn hR
    obtain ⟨-, hinv, hvr⟩ := twoBlocks_ren c hwf h0 h1 hb1 hb2 ds inv hR
    generalize normalizeTwoBlocksDense { c with lits := ds } = r at hinv hvr
    have hwr : r.coeffs.size = r.lits.size := hinv.1
    have hP : ∀ p, p < r.coeffs.size → ∃ q, q < c.lits.size ∧ ds[q]! / 2 = r.lits[p]! / 2 := by
      intro p hp
      have := hvr _ (List.getElem_mem (l := decA r.coeffs r.lits) (n := p) (by simpa using hp))
      simpa [litOfCode_var] using this
    refine ⟨by show r.coeffs.size = (r.lits.map _).size; simp [hwr], ?_⟩
    exact SplitInv_transfer (c := r) rfl rfl
      (fun s e he hb => BlockOn_renMap r inv _ hinj (by omega)
        (fun p hp => hP p (by omega)) hb) hinv.2
  · exact normalizeGeneralF_inv c hwf

/-- **Main theorem.** The fast-path normalizer on `FConstr` computes the
verified normalizer, for well-formed input with a truthful block flag. -/
theorem normalizeFConstr_eq (c : FConstr) (hwf : FWF c) (hs : SplitInv c) :
    fromFConstr (normalizeFConstr c) = normalizeConstr (fromFConstr c) := by
  unfold normalizeFConstr
  dsimp only
  split
  · exact normalizeGeneralF_eq c hwf
  · rename_i hne
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
    split
    · rename_i hsn
      have hsn' : c.split = c.coeffs.size := by simpa using hsn
      have hb : BlockOn c 0 c.coeffs.size := by
        rcases hs with h | h | h
        · omega
        · exact h.2
        · omega
      rw [normalizeConstr_eq_R, fromFConstr_dec c, R_block c hwf hb]
    · rename_i hsn
      have hsn' : c.split ≠ c.coeffs.size := by simpa using hsn
      rcases hs with h | h | h
      · omega
      · omega
      · exact twoBlocks_eq c hwf h.1 h.2.1 h.2.2.1 h.2.2.2

/-! ### (b) The fast normalizer keeps the invariant -/

/-- **(b)** `normalizeFConstr` keeps `FInv`: its output arrays have equal
size and its block flag is truthful. -/
theorem normalizeFConstr_inv (c : FConstr) (h : FInv c) : FInv (normalizeFConstr c) := by
  unfold normalizeFConstr
  dsimp only
  split
  · exact normalizeGeneralF_inv c h.1
  · rename_i hne
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
    split
    · exact h
    · rename_i hsn
      have hsn' : c.split ≠ c.coeffs.size := by simpa using hsn
      rcases h.2 with h' | h' | h'
      · omega
      · omega
      · exact twoBlocks_inv c h.1 h'.1 h'.2.1 h'.2.2.1 h'.2.2.2

/-- `normalizeFConstr_eq` under `FInv`. -/
theorem normalizeFConstr_eq' (c : FConstr) (h : FInv c) :
    fromFConstr (normalizeFConstr c) = normalizeConstr (fromFConstr c) :=
  normalizeFConstr_eq c h.1 h.2

/-- The fast database entry of a source constraint decodes to its
normalization (as `BoolCheckState.fromConstrs` stores it). -/
theorem normalizeFConstr_toFConstr (c : Constr) :
    fromFConstr (normalizeFConstr (toFConstr c)) = normalizeConstr c := by
  rw [normalizeFConstr_eq' _ (toFConstr_inv c), fromFConstr_toFConstr]

/-! ### `rupNegateF` -/

theorem rupNegateF_eq (c : FConstr) (h : FInv c) :
    fromFConstr (rupNegateF c) = rupNegate (fromFConstr c) := by
  unfold rupNegateF rupNegate
  rw [rupNegateWith_eq _ (normalizeFConstr_inv c h).1, normalizeFConstr_eq' c h]

theorem rupNegateF_inv (c : FConstr) (h : FInv c) : FInv (rupNegateF c) :=
  rupNegateWith_inv _ (normalizeFConstr_inv c h)

/-- The negated `rup` target of the step loop. -/
theorem rupNegateF_toFConstr (c : Constr) : fromFConstr (rupNegateF (toFConstr c)) = rupNegate c := by
  rw [rupNegateF_eq _ (toFConstr_inv c), fromFConstr_toFConstr]

/-! ### Blocks at list level: segments and the flag -/

/-- The flag condition on the decoded term list. -/
def SplitL (T : List Term) (s : Nat) : Prop :=
  s = 0 ∨ (s = T.length ∧ IsBlkL T) ∨
    (0 < s ∧ s < T.length ∧ IsBlkL (T.take s) ∧ IsBlkL (T.drop s))

theorem seg_getElem (cs ls : Array Nat) (s e i : Nat) (_hse : e ≤ cs.size)
    (hi : i < (((decA cs ls).drop s).take (e - s)).length) :
    (((decA cs ls).drop s).take (e - s))[i] = (cs[s + i]!, litOfCode ls[s + i]!) := by
  simp only [List.getElem_take, List.getElem_drop, decA_getElem]

theorem seg_length (cs ls : Array Nat) (s e : Nat) (hse : s ≤ e) (he : e ≤ cs.size) :
    (((decA cs ls).drop s).take (e - s)).length = e - s := by
  simp; omega

theorem BlockOn_iff_seg (c : FConstr) (s e : Nat) (hse : s ≤ e) (he : e ≤ c.coeffs.size) :
    BlockOn c s e ↔ IsBlkL (((decA c.coeffs c.lits).drop s).take (e - s)) := by
  have hlen := seg_length c.coeffs c.lits s e hse he
  constructor
  · intro h
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      rw [seg_getElem _ _ _ _ _ he]
      exact h.1 (s + i) (by omega) (by omega)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map]
      rw [seg_getElem _ _ _ _ _ he, seg_getElem _ _ _ _ _ he]
      obtain ⟨g1, g2⟩ := h.2 (s + i) (s + j) (by omega) (by omega) (by omega)
      exact ⟨litOfCode_ne_of g1, by rw [← litOfCode_xor]; exact litOfCode_ne_of g2⟩
  · intro h
    refine ⟨fun p hp1 hp2 => ?_, fun p q hp hpq hq => ?_⟩
    · have := h.1 _ (List.getElem_mem (n := p - s) (by omega))
      rw [seg_getElem _ _ _ _ _ he, show s + (p - s) = p by omega] at this
      exact this
    · have := List.pairwise_iff_getElem.mp h.2 (p - s) (q - s) (by simp; omega) (by simp; omega)
        (by omega)
      simp only [List.getElem_map] at this
      rw [seg_getElem _ _ _ _ _ he, seg_getElem _ _ _ _ _ he, show s + (p - s) = p by omega,
        show s + (q - s) = q by omega] at this
      refine ⟨fun e => this.1 (by rw [e]), fun e => this.2 (by rw [e, litOfCode_xor])⟩

theorem SplitInv_iff (c : FConstr) : SplitInv c ↔ SplitL (decA c.coeffs c.lits) c.split := by
  unfold SplitInv SplitL
  simp only [decA_length]
  have hfull : BlockOn c 0 c.coeffs.size ↔ IsBlkL (decA c.coeffs c.lits) := by
    rw [BlockOn_iff_seg c 0 _ (Nat.zero_le _) (Nat.le_refl _)]
    simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (by simp)]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, hfull.1 h2⟩)
    · refine Or.inr (Or.inr ⟨h1, h2, ?_, ?_⟩)
      · have := (BlockOn_iff_seg c 0 c.split (Nat.zero_le _) (by omega)).1 h3
        simpa using this
      · have := (BlockOn_iff_seg c c.split c.coeffs.size (by omega) (Nat.le_refl _)).1 h4
        rwa [List.take_of_length_le (by simp)] at this
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, hfull.2 h2⟩)
    · refine Or.inr (Or.inr ⟨h1, h2, ?_, ?_⟩)
      · apply (BlockOn_iff_seg c 0 c.split (Nat.zero_le _) (by omega)).2
        simpa using h3
      · apply (BlockOn_iff_seg c c.split c.coeffs.size (by omega) (Nat.le_refl _)).2
        rwa [List.take_of_length_le (by simp)]

theorem IsBlkL_sublist {U V : List Term} (h : V.Sublist U) (hU : IsBlkL U) : IsBlkL V :=
  ⟨fun t ht => hU.1 t (h.subset ht), hU.2.sublist (h.map _)⟩

theorem IsBlkL_filter (U : List Term) (P : Term → Bool) (hU : IsBlkL U) : IsBlkL (U.filter P) :=
  IsBlkL_sublist (List.filter_sublist) hU

/-- Filtering a flagged term list: the flag becomes the number of kept terms
of the first part. -/
theorem SplitL_filter (T : List Term) (s : Nat) (P : Term → Bool) (h : SplitL T s)
    (hs : s ≤ T.length) :
    SplitL (T.filter P) (if s = 0 then 0 else ((T.take s).filter P).length) := by
  split
  · exact Or.inl rfl
  · rename_i hs0
    have hT : T.filter P = (T.take s).filter P ++ (T.drop s).filter P := by
      rw [← List.filter_append, List.take_append_drop]
    have htk : (T.filter P).take ((T.take s).filter P).length = (T.take s).filter P := by
      rw [hT, List.take_left']; rfl
    have hdr : (T.filter P).drop ((T.take s).filter P).length = (T.drop s).filter P := by
      rw [hT, List.drop_left']; rfl
    rcases h with h | ⟨h1, h2⟩ | ⟨_, _, h3, h4⟩
    · exact absurd h hs0
    · subst h1
      rw [List.take_of_length_le (Nat.le_refl _)]
      by_cases hz : (T.filter P).length = 0
      · exact Or.inl hz
      · exact Or.inr (Or.inl ⟨rfl, IsBlkL_filter _ _ h2⟩)
    · by_cases hz : ((T.take s).filter P).length = 0
      · exact Or.inl hz
      · by_cases hf : ((T.drop s).filter P).length = 0
        · refine Or.inr (Or.inl ⟨by rw [hT]; simp [hf], ?_⟩)
          rw [hT, List.eq_nil_of_length_eq_zero hf, List.append_nil]
          exact IsBlkL_filter _ _ h3
        · refine Or.inr (Or.inr ⟨by omega, by rw [hT, List.length_append]; omega, ?_, ?_⟩)
          · rw [htk]; exact IsBlkL_filter _ _ h3
          · rw [hdr]; exact IsBlkL_filter _ _ h4

/-! ### Weakening -/

theorem length_filter_not (L : List Term) (Q : Term → Bool) :
    (L.filter (fun t => !Q t)).length + (L.filter Q).length = L.length := by
  induction L with
  | nil => rfl
  | cons t L ih => cases h : Q t <;> simp [h] <;> omega

theorem take_succ_getElem {α : Type} (L : List α) (k : Nat) (hk : k < L.length) :
    L.take (k + 1) = L.take k ++ [L[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl

theorem coeffSumR_append (U V : List Term) :
    Sat.PB.coeffSumR (U ++ V) = Sat.PB.coeffSumR U + Sat.PB.coeffSumR V := by
  rw [coeffSumR_eq, coeffSumR_eq, coeffSumR_eq, List.map_append, List.sum_append]

theorem weakenFConstr_spec (c : FConstr) (hwf : FWF c) (v : Nat) :
    (weakenFConstr c v).coeffs.size = (weakenFConstr c v).lits.size ∧
    decA (weakenFConstr c v).coeffs (weakenFConstr c v).lits =
      (decA c.coeffs c.lits).filter (fun t => !(t.2.var == v)) ∧
    (weakenFConstr c v).degree =
      c.degree - Sat.PB.coeffSumR ((decA c.coeffs c.lits).filter (fun t => t.2.var == v)) ∧
    (c.split ≤ c.coeffs.size → (weakenFConstr c v).split = if c.split = 0 then 0 else
      (((decA c.coeffs c.lits).take c.split).filter (fun t => !(t.2.var == v))).length) := by
  have hwf' : c.coeffs.size = c.lits.size := hwf
  unfold weakenFConstr
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, Id.run_pure]
  generalize hT : decA c.coeffs c.lits = T
  have hTl : T.length = c.lits.size := by rw [← hT, decA_length, hwf']
  have hTk : ∀ k (hk : k < T.length), T[k] = (c.coeffs[k]!, litOfCode c.lits[k]!) := by
    intro k hk; subst hT; simp
  generalize hF : List.foldl _ (⟨Array.mkEmpty c.lits.size, Array.mkEmpty c.lits.size, 0, 0⟩ :
    Array Nat × Array Nat × Nat × Nat) (List.range' 0 c.lits.size) = F
  have H : (fun k (r : Array Nat × Array Nat × Nat × Nat) =>
      r.fst.size = r.snd.fst.size ∧
      decA r.fst r.snd.fst = (T.take k).filter (fun t => !(t.2.var == v)) ∧
      r.snd.snd.fst = Sat.PB.coeffSumR ((T.take k).filter (fun t => t.2.var == v)) ∧
      r.snd.snd.snd = ((T.take (min k c.split)).filter (fun t => t.2.var == v)).length)
      (0 + c.lits.size) F := by
    rw [← hF]
    refine normFoldl_range'_inv (fun k (r : Array Nat × Array Nat × Nat × Nat) =>
      r.fst.size = r.snd.fst.size ∧
      decA r.fst r.snd.fst = (T.take k).filter (fun t => !(t.2.var == v)) ∧
      r.snd.snd.fst = Sat.PB.coeffSumR ((T.take k).filter (fun t => t.2.var == v)) ∧
      r.snd.snd.snd = ((T.take (min k c.split)).filter (fun t => t.2.var == v)).length)
      _ 0 c.lits.size _
      ⟨by simp [Array.mkEmpty], by simp [decA, Array.mkEmpty], by simp; rfl, by simp⟩ ?_
    · intro k r _ hk ⟨g1, g2, g3, g4⟩
      have hkT : k < T.length := by omega
      have hvar : (T[k]'hkT).2.var = c.lits[k]! / 2 := by rw [hTk]; exact decLit_var _
      rw [take_succ_getElem T k hkT]
      split
      · rename_i hq
        have hq' : (T[k]'hkT).2.var = v := by rw [hvar]; simpa using hq
        have e1 : (T.take k ++ [T[k]]).filter (fun t => !(t.2.var == v)) =
            (T.take k).filter (fun t => !(t.2.var == v)) := by rw [List.filter_append]; simp [hq']
        have e2 : (T.take k ++ [T[k]]).filter (fun t => t.2.var == v) =
            (T.take k).filter (fun t => t.2.var == v) ++ [T[k]] := by rw [List.filter_append]; simp [hq']
        split
        · rename_i hks
          refine ⟨g1, by rw [e1]; exact g2, ?_, ?_⟩
          · rw [e2, coeffSumR_append, g3, hTk]; simp [Sat.PB.coeffSumR]
          · rw [show min (k + 1) c.split = k + 1 by omega, show min k c.split = k by omega] at *
            rw [take_succ_getElem T k hkT, e2, g4]; simp
        · rename_i hks
          refine ⟨g1, by rw [e1]; exact g2, ?_, ?_⟩
          · rw [e2, coeffSumR_append, g3, hTk]; simp [Sat.PB.coeffSumR]
          · rw [g4, show min (k + 1) c.split = min k c.split by omega]
      · rename_i hq
        have hq' : ¬ (T[k]'hkT).2.var = v := by rw [hvar]; simpa using hq
        have e1 : (T.take k ++ [T[k]]).filter (fun t => !(t.2.var == v)) =
            (T.take k).filter (fun t => !(t.2.var == v)) ++ [T[k]] := by rw [List.filter_append]; simp [hq']
        have e2 : (T.take k ++ [T[k]]).filter (fun t => t.2.var == v) =
            (T.take k).filter (fun t => t.2.var == v) := by rw [List.filter_append]; simp [hq']
        refine ⟨by simp [g1], ?_, by rw [e2]; exact g3, ?_⟩
        · rw [decA_push _ _ _ _ g1, g2, e1, hTk]
        · rw [g4]
          by_cases hks : k < c.split
          · rw [show min (k + 1) c.split = k + 1 by omega, show min k c.split = k by omega,
              take_succ_getElem T k hkT, List.filter_append]
            simp [hq']
          · rw [show min (k + 1) c.split = min k c.split by omega]
  simp only [Nat.zero_add] at H
  obtain ⟨h1, h2, h3, h4⟩ := H
  rw [← hTl, List.take_of_length_le (Nat.le_refl _)] at h2 h3
  refine ⟨h1, h2, by rw [h3], fun hsp => ?_⟩
  simp only [beq_iff_eq]
  split
  · rfl
  · rename_i hs
    rw [h4]
    rw [show min c.lits.size c.split = c.split by omega]
    have := length_filter_not (T.take c.split) (fun t => t.2.var == v)
    rw [List.length_take, show min c.split T.length = c.split by omega] at this
    omega

theorem SplitInv.le {c : FConstr} (h : SplitInv c) : c.split ≤ c.coeffs.size := by
  rcases h with h | h | h <;> omega

theorem weakenFConstr_eq (c : FConstr) (hwf : FWF c) (v : Nat) :
    fromFConstr (weakenFConstr c v) = weakenConstr (fromFConstr c) v := by
  obtain ⟨-, e2, e3, -⟩ := weakenFConstr_spec c hwf v
  rw [fromFConstr_dec, fromFConstr_dec c, e2, e3]
  rfl

theorem weakenFConstr_inv (c : FConstr) (h : FInv c) (v : Nat) : FInv (weakenFConstr c v) := by
  obtain ⟨e1, e2, -, e4⟩ := weakenFConstr_spec c h.1 v
  refine ⟨e1, ?_⟩
  rw [SplitInv_iff, e2, e4 h.2.le]
  exact SplitL_filter _ _ _ ((SplitInv_iff c).1 h.2) (by simpa using h.2.le)

/-! ### Zero stripping -/

theorem stripZero_eq_filter (L : List Term) : Sat.PB.stripZero L = L.filter (fun t => t.1 != 0) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    obtain ⟨a, l⟩ := t
    by_cases ha : a = 0 <;> simp [Sat.PB.stripZero, ha, ih]

theorem stripZeroF_spec (c : FConstr) (cs : Array Nat) (d : Nat) (hcs : cs.size = c.lits.size) :
    (stripZeroF c cs d).coeffs.size = (stripZeroF c cs d).lits.size ∧
    decA (stripZeroF c cs d).coeffs (stripZeroF c cs d).lits =
      (decA cs c.lits).filter (fun t => t.1 != 0) ∧
    (stripZeroF c cs d).degree = d ∧
    (stripZeroF c cs d).split =
      if c.lits.size ≠ 0 ∧ c.split = c.lits.size then (stripZeroF c cs d).coeffs.size else 0 := by
  unfold stripZeroF
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, Id.run_pure]
  generalize hT : decA cs c.lits = T
  have hTl : T.length = c.lits.size := by rw [← hT, decA_length, hcs]
  have hTk : ∀ k (hk : k < T.length), T[k] = (cs[k]!, litOfCode c.lits[k]!) := by
    intro k hk; subst hT; simp
  generalize hF : List.foldl _ (⟨Array.mkEmpty c.lits.size, Array.mkEmpty c.lits.size⟩ :
    Array Nat × Array Nat) (List.range' 0 c.lits.size) = F
  have H : (fun k (r : Array Nat × Array Nat) => r.fst.size = r.snd.size ∧
      decA r.fst r.snd = (T.take k).filter (fun t => t.1 != 0)) (0 + c.lits.size) F := by
    rw [← hF]
    refine normFoldl_range'_inv (fun k (r : Array Nat × Array Nat) =>
      r.fst.size = r.snd.size ∧ decA r.fst r.snd = (T.take k).filter (fun t => t.1 != 0))
      _ 0 c.lits.size _ ⟨by simp [Array.mkEmpty], by simp [decA, Array.mkEmpty]⟩ ?_
    intro k r _ hk ⟨g1, g2⟩
    have hkT : k < T.length := by omega
    rw [take_succ_getElem T k hkT, List.filter_append]
    split
    · rename_i hz
      refine ⟨by simp [g1], ?_⟩
      rw [decA_push _ _ _ _ g1, g2, hTk]
      simp only [bne_iff_ne, ne_eq] at hz
      simp [hz]
    · rename_i hz
      refine ⟨g1, ?_⟩
      rw [g2, hTk]
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
      simp [hz]
  simp only [Nat.zero_add] at H
  obtain ⟨h1, h2⟩ := H
  rw [← hTl, List.take_of_length_le (Nat.le_refl _)] at h2
  refine ⟨h1, h2, by simp, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]

theorem stripZeroF_eq (c : FConstr) (cs : Array Nat) (d : Nat) (hcs : cs.size = c.lits.size) :
    fromFConstr (stripZeroF c cs d) = ⟨Sat.PB.stripZero (decA cs c.lits), d⟩ := by
  obtain ⟨-, e2, e3, -⟩ := stripZeroF_spec c cs d hcs
  rw [fromFConstr_dec, e2, e3, stripZero_eq_filter]

theorem stripZeroF_inv (c : FConstr) (cs : Array Nat) (d : Nat) (hcs : cs.size = c.lits.size)
    (h : FInv c) : FInv (stripZeroF c cs d) := by
  obtain ⟨e1, e2, -, e4⟩ := stripZeroF_spec c cs d hcs
  refine ⟨e1, ?_⟩
  generalize stripZeroF c cs d = out at e1 e2 e4 ⊢
  unfold SplitInv
  rw [e4]
  split
  · rename_i hs
    have hwf : c.coeffs.size = c.lits.size := h.1
    have hb : IsBlkL (decA c.coeffs c.lits) := by
      rcases (SplitInv_iff c).1 h.2 with h' | ⟨_, h'⟩ | h'
      · omega
      · exact h'
      · have := h'.2.1; simp at this; omega
    refine Or.inr (Or.inl ⟨rfl, BlockOn_of_IsBlkL _ _ _ _ ?_⟩)
    rw [e2]
    refine ⟨fun t ht => by simpa using (List.mem_filter.mp ht).2, ?_⟩
    have hmap : (decA cs c.lits).map (·.2) = (decA c.coeffs c.lits).map (·.2) := by
      apply List.ext_getElem
      · simp [hcs, hwf]
      · intro i h1 h2; simp
    exact hb.2.sublist (by rw [← hmap]; exact (List.filter_sublist).map _)
  · exact Or.inl rfl

/-! ### Generic map-and-sum loops -/

theorem foldl_pushsum (F G : Nat → Nat) : ∀ (n s : Nat) (A : Array Nat) (s0 : Nat),
    List.foldl (fun (b : Array Nat × Nat) a => ⟨b.fst.push (F a), b.snd + G a⟩) ⟨A, s0⟩
      (List.range' s n) = ⟨A ++ ((List.range' s n).map F).toArray, s0 + ((List.range' s n).map G).sum⟩
  | 0, s, A, s0 => by simp
  | n + 1, s, A, s0 => by
    rw [List.range'_succ, List.foldl_cons, foldl_pushsum F G n (s + 1)]
    simp only [List.map_cons, List.sum_cons, Prod.mk.injEq]
    constructor
    · apply Array.ext'; simp
    · omega

theorem foldl_sum (G : Nat → Nat) : ∀ (n s s0 : Nat),
    List.foldl (fun (b : Nat) a => b + G a) s0 (List.range' s n) = s0 + ((List.range' s n).map G).sum
  | 0, s, s0 => by simp
  | n + 1, s, s0 => by
    rw [List.range'_succ, List.foldl_cons, foldl_sum G n (s + 1)]
    simp only [List.map_cons, List.sum_cons]; omega

theorem decA_ofFn (F : Nat → Nat) (ls : Array Nat) (n : Nat) (A : Array Nat) (hA : A.size = 0) :
    decA (A ++ ((List.range' 0 n).map F).toArray) ls =
      (List.range' 0 n).map (fun i => (F i, litOfCode ls[i]!)) := by
  have hA' : A = #[] := Array.eq_empty_of_size_eq_zero hA
  subst hA'
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [decA_getElem, List.getElem_map, List.getElem_range']
    simp only [List.append_toArray, List.nil_append, decA_length, List.size_toArray,
      List.length_map, List.length_range'] at h1
    rw [getElem!_pos _ i (by simp; omega)]
    simp

theorem decA_range' (cs ls : Array Nat) :
    decA cs ls = (List.range' 0 cs.size).map (fun i => (cs[i]!, litOfCode ls[i]!)) := by
  unfold decA; rw [List.range_eq_range']

theorem litOfCode_odd (l : Nat) (h : l % 2 = 1) : litOfCode l = .neg (l / 2) := by
  unfold litOfCode; simp [h]

theorem litOfCode_even (l : Nat) (h : ¬ l % 2 = 1) : litOfCode l = .pos (l / 2) := by
  unfold litOfCode; simp; omega

/-! ### Variable-form division `k c` -/

theorem cgOffset_code (k : Nat) (cs ls : Array Nat) : ∀ (n s : Nat),
    Sat.PB.cgOffset k ((List.range' s n).map (fun i => (cs[i]!, litOfCode ls[i]!))) =
      ((List.range' s n).map (fun i => if ls[i]! % 2 = 1 then cs[i]! % k else 0)).sum
  | 0, s => rfl
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, List.map_cons, List.sum_cons, ← cgOffset_code k cs ls n]
    by_cases h : ls[s]! % 2 = 1
    · rw [litOfCode_odd _ h, ite_eq_left h]; rfl
    · rw [litOfCode_even _ h, ite_eq_right h]; simp [Sat.PB.cgOffset]

theorem cgDivFConstr_eq (c : FConstr) (hwf : FWF c) (k : Nat) :
    fromFConstr (cgDivFConstr c k) = Sat.PB.cgDivConstr (fromFConstr c) k := by
  have hwf' : c.coeffs.size = c.lits.size := hwf
  unfold cgDivFConstr
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, Id.run_pure]
  have hfun : (fun (b : Array Nat × Nat) (a : Nat) =>
      if (c.lits[a]! % 2 == 1) = true then (⟨b.fst.push (c.coeffs[a]! / k), b.snd + c.coeffs[a]! % k⟩ :
        Array Nat × Nat)
      else ⟨b.fst.push (Sat.PB.ceilDiv c.coeffs[a]! k), b.snd⟩) =
      fun (b : Array Nat × Nat) (a : Nat) => ⟨b.fst.push (if c.lits[a]! % 2 = 1 then c.coeffs[a]! / k
        else Sat.PB.ceilDiv c.coeffs[a]! k), b.snd + if c.lits[a]! % 2 = 1 then c.coeffs[a]! % k else 0⟩ := by
    funext b a
    by_cases h : c.lits[a]! % 2 = 1 <;> simp [h]
  rw [hfun, foldl_pushsum]
  simp only [Nat.zero_add]
  rw [stripZeroF_eq _ _ _ (by simp [Array.mkEmpty]), fromFConstr_dec c,
    decA_ofFn _ _ _ _ (by simp [Array.mkEmpty])]
  unfold Sat.PB.cgDivConstr
  simp only [decA_range', hwf', cgOffset_code, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  by_cases h : c.lits[i]! % 2 = 1
  · rw [ite_eq_left h, litOfCode_odd _ h]; rfl
  · rw [ite_eq_right h, litOfCode_even _ h]; rfl

theorem cgDivFConstr_inv (c : FConstr) (h : FInv c) (k : Nat) : FInv (cgDivFConstr c k) := by
  unfold cgDivFConstr
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, Id.run_pure]
  apply stripZeroF_inv _ _ _ _ h
  have : ∀ (L : List Nat) (A : Array Nat) (s : Nat), (List.foldl (fun (b : Array Nat × Nat) (a : Nat) =>
      if (c.lits[a]! % 2 == 1) = true then (⟨b.fst.push (c.coeffs[a]! / k), b.snd + c.coeffs[a]! % k⟩ :
        Array Nat × Nat)
      else ⟨b.fst.push (Sat.PB.ceilDiv c.coeffs[a]! k), b.snd⟩) ⟨A, s⟩ L).fst.size = A.size + L.length := by
    intro L
    induction L with
    | nil => intro A s; simp
    | cons x L ih =>
      intro A s
      rw [List.foldl_cons]
      split
      · rw [ih]; simp; omega
      · rw [ih]; simp; omega
  rw [this]; simp [Array.mkEmpty]

/-! ### MIR cuts `k n`, `k m` -/

theorem mirFConstr_eq (c : FConstr) (hwf : FWF c) (k : Nat) :
    fromFConstr (mirFConstr c k) = Sat.PB.mirConstr (fromFConstr c) k := by
  have hwf' : c.coeffs.size = c.lits.size := hwf
  unfold mirFConstr Sat.PB.mirConstr
  dsimp only
  rw [stripZeroF_eq _ _ _ (by simp [hwf']), fromFConstr_dec c, decA_mapC]
  congr 2

theorem mirFConstr_inv (c : FConstr) (h : FInv c) (k : Nat) : FInv (mirFConstr c k) := by
  unfold mirFConstr
  exact stripZeroF_inv _ _ _ (by simp [show c.coeffs.size = c.lits.size from h.1]) h

theorem mirVarOffset_code (k : Nat) (cs ls : Array Nat) : ∀ (n s : Nat),
    Sat.PB.mirVarOffset k ((List.range' s n).map (fun i => (cs[i]!, litOfCode ls[i]!))) =
      ((List.range' s n).map (fun i => if ls[i]! % 2 = 1 then Sat.PB.mirShift k cs[i]! else 0)).sum
  | 0, s => rfl
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, List.map_cons, List.sum_cons, ← mirVarOffset_code k cs ls n]
    by_cases h : ls[s]! % 2 = 1
    · rw [litOfCode_odd _ h, ite_eq_left h]; rfl
    · rw [litOfCode_even _ h, ite_eq_right h]; simp [Sat.PB.mirVarOffset]

theorem mirVarMin_code (k r : Nat) (cs ls : Array Nat) : ∀ (n s : Nat),
    Sat.PB.mirVarMin k r ((List.range' s n).map (fun i => (cs[i]!, litOfCode ls[i]!))) =
      ((List.range' s n).map (fun i =>
        if ls[i]! % 2 = 1 then min (Sat.PB.mirShift k cs[i]!) r else 0)).sum
  | 0, s => rfl
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, List.map_cons, List.sum_cons, ← mirVarMin_code k r cs ls n]
    by_cases h : ls[s]! % 2 = 1
    · rw [litOfCode_odd _ h, ite_eq_left h]; rfl
    · rw [litOfCode_even _ h, ite_eq_right h]; simp [Sat.PB.mirVarMin]

theorem mirVarFConstr_eq (c : FConstr) (hwf : FWF c) (k : Nat) :
    fromFConstr (mirVarFConstr c k) = Sat.PB.mirVarConstr (fromFConstr c) k := by
  have hwf' : c.coeffs.size = c.lits.size := hwf
  unfold mirVarFConstr
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, Id.run_pure]
  have hfun1 : (fun (b : Nat) (a : Nat) =>
      if (c.lits[a]! % 2 == 1) = true then b + Sat.PB.mirShift k c.coeffs[a]! else b) =
      fun (b : Nat) (a : Nat) => b + if c.lits[a]! % 2 = 1 then Sat.PB.mirShift k c.coeffs[a]! else 0 := by
    funext b a
    by_cases h : c.lits[a]! % 2 = 1 <;> simp [h]
  rw [hfun1, foldl_sum, Nat.zero_add]
  generalize hoff : ((List.range' 0 c.lits.size).map (fun a =>
    if c.lits[a]! % 2 = 1 then Sat.PB.mirShift k c.coeffs[a]! else 0)).sum = off
  generalize hr : (c.degree + off) % k = r
  have hfun2 : (fun (b : Array Nat × Nat) (a : Nat) =>
      if (c.lits[a]! % 2 == 1) = true then (⟨b.fst.push (Sat.PB.ceilDiv c.coeffs[a]! k * r -
          min (Sat.PB.mirShift k c.coeffs[a]!) r), b.snd + min (Sat.PB.mirShift k c.coeffs[a]!) r⟩ :
        Array Nat × Nat)
      else ⟨b.fst.push (Sat.PB.mirF k r c.coeffs[a]!), b.snd⟩) =
      fun (b : Array Nat × Nat) (a : Nat) => ⟨b.fst.push (if c.lits[a]! % 2 = 1 then
        Sat.PB.ceilDiv c.coeffs[a]! k * r - min (Sat.PB.mirShift k c.coeffs[a]!) r
        else Sat.PB.mirF k r c.coeffs[a]!),
        b.snd + if c.lits[a]! % 2 = 1 then min (Sat.PB.mirShift k c.coeffs[a]!) r else 0⟩ := by
    funext b a
    by_cases h : c.lits[a]! % 2 = 1 <;> simp [h]
  rw [hfun2, foldl_pushsum]
  simp only [Nat.zero_add]
  rw [stripZeroF_eq _ _ _ (by simp [Array.mkEmpty]), fromFConstr_dec c,
    decA_ofFn _ _ _ _ (by simp [Array.mkEmpty])]
  unfold Sat.PB.mirVarConstr
  simp only [decA_range', hwf', mirVarOffset_code, mirVarMin_code, List.map_map, hoff, hr]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  by_cases h : c.lits[i]! % 2 = 1
  · rw [ite_eq_left h, litOfCode_odd _ h]; rfl
  · rw [ite_eq_right h, litOfCode_even _ h]; rfl

theorem mirVarFConstr_inv (c : FConstr) (h : FInv c) (k : Nat) : FInv (mirVarFConstr c k) := by
  unfold mirVarFConstr
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, Id.run_pure]
  apply stripZeroF_inv _ _ _ _ h
  generalize (c.degree + List.foldl _ 0 (List.range' 0 c.lits.size)) % k = r
  have hfun2 : (fun (b : Array Nat × Nat) (a : Nat) =>
      if (c.lits[a]! % 2 == 1) = true then (⟨b.fst.push (Sat.PB.ceilDiv c.coeffs[a]! k * r -
          min (Sat.PB.mirShift k c.coeffs[a]!) r), b.snd + min (Sat.PB.mirShift k c.coeffs[a]!) r⟩ :
        Array Nat × Nat)
      else ⟨b.fst.push (Sat.PB.mirF k r c.coeffs[a]!), b.snd⟩) =
      fun (b : Array Nat × Nat) (a : Nat) => ⟨b.fst.push (if c.lits[a]! % 2 = 1 then
        Sat.PB.ceilDiv c.coeffs[a]! k * r - min (Sat.PB.mirShift k c.coeffs[a]!) r
        else Sat.PB.mirF k r c.coeffs[a]!),
        b.snd + if c.lits[a]! % 2 = 1 then min (Sat.PB.mirShift k c.coeffs[a]!) r else 0⟩ := by
    funext b a
    by_cases h : c.lits[a]! % 2 = 1 <;> simp [h]
  rw [hfun2, foldl_pushsum]
  simp [Array.mkEmpty]

/-! ### Runs of weakenings (`weakenRunF`) -/

/-- On a block the verified normalizer is the identity, for every degree. -/
theorem normalizeConstr_blk (ts : List Term) (d : Nat) (h : IsBlkL ts) :
    normalizeConstr ⟨ts, d⟩ = ⟨ts, d⟩ := by
  obtain ⟨h1, h2⟩ := h
  have hp := List.pairwise_iff_getElem.mp h2
  rw [normalizeConstr_eq_R]
  apply R_fix
  · rw [findZeroIdx_none_iff]; exact h1
  · apply fvc_none
    intro p hp' r hr hpr
    have := hp p r (by simpa using hp') (by simpa using hr) hpr
    simpa using this.2
  · apply flt_go_none _ _ _ 0 rfl
    intro p hp' r hr hpr
    have := hp p r (by simpa using hp') (by simpa using hr) hpr
    simpa using this.1

theorem weakenByF_spec (c : FConstr) (hwf : FWF c) (rm : Nat → Bool) :
    (weakenByF c rm).coeffs.size = (weakenByF c rm).lits.size ∧
    decA (weakenByF c rm).coeffs (weakenByF c rm).lits =
      (decA c.coeffs c.lits).filter (fun t => !rm t.2.var) ∧
    (weakenByF c rm).degree =
      c.degree - Sat.PB.coeffSumR ((decA c.coeffs c.lits).filter (fun t => rm t.2.var)) ∧
    (c.split ≤ c.coeffs.size → (weakenByF c rm).split = if c.split = 0 then 0 else
      (((decA c.coeffs c.lits).take c.split).filter (fun t => !rm t.2.var)).length) := by
  have hwf' : c.coeffs.size = c.lits.size := hwf
  unfold weakenByF
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, Id.run_pure]
  generalize hT : decA c.coeffs c.lits = T
  have hTl : T.length = c.lits.size := by rw [← hT, decA_length, hwf']
  have hTk : ∀ k (hk : k < T.length), T[k] = (c.coeffs[k]!, litOfCode c.lits[k]!) := by
    intro k hk; subst hT; simp
  generalize hF : List.foldl _ (⟨Array.mkEmpty c.lits.size, Array.mkEmpty c.lits.size, 0, 0⟩ :
    Array Nat × Array Nat × Nat × Nat) (List.range' 0 c.lits.size) = F
  have H : (fun k (r : Array Nat × Array Nat × Nat × Nat) =>
      r.fst.size = r.snd.fst.size ∧
      decA r.fst r.snd.fst = (T.take k).filter (fun t => !rm t.2.var) ∧
      r.snd.snd.fst = Sat.PB.coeffSumR ((T.take k).filter (fun t => rm t.2.var)) ∧
      r.snd.snd.snd = ((T.take (min k c.split)).filter (fun t => rm t.2.var)).length)
      (0 + c.lits.size) F := by
    rw [← hF]
    refine normFoldl_range'_inv (fun k (r : Array Nat × Array Nat × Nat × Nat) =>
      r.fst.size = r.snd.fst.size ∧
      decA r.fst r.snd.fst = (T.take k).filter (fun t => !rm t.2.var) ∧
      r.snd.snd.fst = Sat.PB.coeffSumR ((T.take k).filter (fun t => rm t.2.var)) ∧
      r.snd.snd.snd = ((T.take (min k c.split)).filter (fun t => rm t.2.var)).length)
      _ 0 c.lits.size _
      ⟨by simp [Array.mkEmpty], by simp [decA, Array.mkEmpty], by simp [Sat.PB.coeffSumR], by simp⟩ ?_
    · intro k r _ hk ⟨g1, g2, g3, g4⟩
      have hkT : k < T.length := by omega
      have hvar : (T[k]'hkT).2.var = c.lits[k]! / 2 := by rw [hTk]; exact decLit_var _
      rw [take_succ_getElem T k hkT]
      split
      · rename_i hq
        have hq' : rm (T[k]'hkT).2.var = true := by rw [hvar]; simpa using hq
        have e1 : (T.take k ++ [T[k]]).filter (fun t => !rm t.2.var) =
            (T.take k).filter (fun t => !rm t.2.var) := by rw [List.filter_append]; simp [hq']
        have e2 : (T.take k ++ [T[k]]).filter (fun t => rm t.2.var) =
            (T.take k).filter (fun t => rm t.2.var) ++ [T[k]] := by rw [List.filter_append]; simp [hq']
        split
        · rename_i hks
          refine ⟨g1, by rw [e1]; exact g2, ?_, ?_⟩
          · rw [e2, coeffSumR_append, g3, hTk]; simp [Sat.PB.coeffSumR]
          · rw [show min (k + 1) c.split = k + 1 by omega, show min k c.split = k by omega] at *
            rw [take_succ_getElem T k hkT, e2, g4]; simp
        · rename_i hks
          refine ⟨g1, by rw [e1]; exact g2, ?_, ?_⟩
          · rw [e2, coeffSumR_append, g3, hTk]; simp [Sat.PB.coeffSumR]
          · rw [g4, show min (k + 1) c.split = min k c.split by omega]
      · rename_i hq
        have hq' : ¬ rm (T[k]'hkT).2.var = true := by rw [hvar]; simpa using hq
        have e1 : (T.take k ++ [T[k]]).filter (fun t => !rm t.2.var) =
            (T.take k).filter (fun t => !rm t.2.var) ++ [T[k]] := by rw [List.filter_append]; simp [hq']
        have e2 : (T.take k ++ [T[k]]).filter (fun t => rm t.2.var) =
            (T.take k).filter (fun t => rm t.2.var) := by rw [List.filter_append]; simp [hq']
        refine ⟨by simp [g1], ?_, by rw [e2]; exact g3, ?_⟩
        · rw [decA_push _ _ _ _ g1, g2, e1, hTk]
        · rw [g4]
          by_cases hks : k < c.split
          · rw [show min (k + 1) c.split = k + 1 by omega, show min k c.split = k by omega,
              take_succ_getElem T k hkT, List.filter_append]
            simp [hq']
          · rw [show min (k + 1) c.split = min k c.split by omega]
  simp only [Nat.zero_add] at H
  obtain ⟨h1, h2, h3, h4⟩ := H
  rw [← hTl, List.take_of_length_le (Nat.le_refl _)] at h2 h3
  refine ⟨h1, h2, by rw [h3], fun hsp => ?_⟩
  simp only [beq_iff_eq]
  split
  · rfl
  · rename_i hs
    rw [h4]
    rw [show min c.lits.size c.split = c.split by omega]
    have := length_filter_not (T.take c.split) (fun t => rm t.2.var)
    rw [List.length_take, show min c.split T.length = c.split by omega] at this
    omega

theorem weakenByF_eq (c : FConstr) (hwf : FWF c) (rm : Nat → Bool) :
    fromFConstr (weakenByF c rm) =
      ⟨(decA c.coeffs c.lits).filter (fun t => !rm t.2.var),
       c.degree - Sat.PB.coeffSumR ((decA c.coeffs c.lits).filter (fun t => rm t.2.var))⟩ := by
  obtain ⟨-, e2, e3, -⟩ := weakenByF_spec c hwf rm
  rw [fromFConstr_dec, e2, e3]

theorem weakenByF_inv (c : FConstr) (h : FInv c) (rm : Nat → Bool) :
    FInv (weakenByF c rm) := by
  obtain ⟨e1, e2, -, e4⟩ := weakenByF_spec c h.1 rm
  refine ⟨e1, ?_⟩
  rw [SplitInv_iff, e2, e4 h.2.le]
  exact SplitL_filter _ _ _ ((SplitInv_iff c).1 h.2) (by simpa using h.2.le)

/-- One weakening step of the verified pol machine (`execPolOne`, `w`). -/
def weakStepV (C : Constr) (v : Nat) : Constr := weakenConstr (normalizeConstr C) v

theorem coeffSumR_filter_or (ts : List Term) (P Q : Term → Bool) :
    Sat.PB.coeffSumR (ts.filter (fun t => P t || Q t)) =
      Sat.PB.coeffSumR (ts.filter P) +
        Sat.PB.coeffSumR ((ts.filter (fun t => !P t)).filter Q) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases hP : P t <;> cases hQ : Q t <;>
      simp [hP, hQ, Sat.PB.coeffSumR, ih] <;> omega

/-- A run of verified weakening steps on a block removes the terms of all
its variables at once; the degree drops by the sum of the removed
coefficients (truncated at 0). Weakening a variable twice, or one that does
not occur, removes nothing. -/
theorem weakSteps_blk : ∀ (vs : List Nat) (ts : List Term) (d : Nat), IsBlkL ts →
    vs.foldl weakStepV ⟨ts, d⟩ =
      ⟨ts.filter (fun t => !vs.contains t.2.var),
       d - Sat.PB.coeffSumR (ts.filter (fun t => vs.contains t.2.var))⟩
  | [], ts, d, _ => by
    rw [List.foldl_nil, List.filter_eq_self.mpr (by simp), List.filter_eq_nil_iff.mpr (by simp)]
    rfl
  | v :: vs, ts, d, h => by
    rw [List.foldl_cons, weakStepV, normalizeConstr_blk ts d h, weakenConstr]
    dsimp only
    rw [weakSteps_blk vs _ _ (IsBlkL_filter _ _ h), List.filter_filter, Nat.sub_sub,
      ← coeffSumR_filter_or]
    congr 2
    all_goals
      try congr 2
      funext t
      rw [List.contains_cons]
      try (cases t.2.var == v <;> cases vs.contains t.2.var <;> rfl)

theorem foldl_insert_contains_list (L : List Nat) (s : Std.HashSet Nat) (x : Nat) :
    (L.foldl (fun s y => s.insert y) s).contains x = (L.contains x || s.contains x) := by
  induction L generalizing s with
  | nil => simp
  | cons y L ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert, List.contains_cons]
    by_cases h : y = x
    · subst h; simp
    · have h' : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      rw [beq_eq_false_iff_ne.mpr h, h']
      simp

/-- The fast sequential weakening steps compute the verified ones. -/
theorem weakStepsF_rel : ∀ (vs : List Nat) (c : FConstr), FInv c →
    fromFConstr (vs.foldl (fun c x => weakenFConstr (normalizeFConstr c) x) c) =
      vs.foldl weakStepV (fromFConstr c) ∧
    FInv (vs.foldl (fun c x => weakenFConstr (normalizeFConstr c) x) c)
  | [], _, h => ⟨rfl, h⟩
  | x :: vs, c, h => by
    simp only [List.foldl_cons]
    have hn := normalizeFConstr_inv c h
    have h1 : fromFConstr (weakenFConstr (normalizeFConstr c) x) = weakStepV (fromFConstr c) x := by
      rw [weakenFConstr_eq _ hn.1, normalizeFConstr_eq' c h]; rfl
    rw [← h1]
    exact weakStepsF_rel vs _ (weakenFConstr_inv _ hn x)

/-- `weakenRunF` computes the verified weakening steps by `v` and then by
each of `vs`, and keeps `FInv`. -/
theorem weakenRunF_rel (c : FConstr) (h : FInv c) (v : Nat) (vs : List Nat) :
    fromFConstr (weakenRunF c v vs) = (v :: vs).foldl weakStepV (fromFConstr c) ∧
      FInv (weakenRunF c v vs) := by
  have hn := normalizeFConstr_inv c h
  have hN := normalizeFConstr_eq' c h
  unfold weakenRunF
  dsimp only
  split
  · rename_i hb
    have hb' : (normalizeFConstr c).split = (normalizeFConstr c).coeffs.size := by simpa using hb
    refine ⟨?_, weakenByF_inv _ hn _⟩
    have e0 : weakStepV (fromFConstr c) v = weakenConstr (fromFConstr (normalizeFConstr c)) v := by
      rw [hN]; rfl
    conv => rhs; rw [List.foldl_cons, e0]
    generalize normalizeFConstr c = c0 at hn hb' ⊢
    have hblk : IsBlkL (decA c0.coeffs c0.lits) := by
      have hs := (SplitInv_iff c0).1 hn.2
      rw [hb'] at hs
      rcases hs with h0 | ⟨-, hB⟩ | ⟨-, hlt, -⟩
      · have : decA c0.coeffs c0.lits = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
        rw [this]; exact ⟨by simp, List.Pairwise.nil⟩
      · exact hB
      · simp at hlt
    have e1 : weakenConstr (fromFConstr c0) v = weakStepV (fromFConstr c0) v := by
      unfold weakStepV
      rw [fromFConstr_dec c0, normalizeConstr_blk _ _ hblk]
    conv => rhs; rw [e1, ← List.foldl_cons]
    rw [weakenByF_eq _ hn.1, fromFConstr_dec c0, weakSteps_blk _ _ _ hblk]
    have hc : ∀ x, ((v :: vs).foldl (fun s y => s.insert y) ({} : Std.HashSet Nat)).contains x =
        (v :: vs).contains x := by
      intro x
      rw [foldl_insert_contains_list, Std.HashSet.contains_empty, Bool.or_false]
    simp only [hc]
  · obtain ⟨e1, e2⟩ := weakStepsF_rel vs (weakenFConstr (normalizeFConstr c) v)
      (weakenFConstr_inv _ hn v)
    refine ⟨?_, e2⟩
    rw [e1, weakenFConstr_eq _ hn.1, hN]
    rfl

/-! ### (d) The pol stack machine -/

/-- Decoding of a fast stack element. -/
def decElem : FStackElem → StackElem
  | .constr c => .constr (fromFConstr c)
  | .nat n => .nat n

/-- Every constraint on the fast stack satisfies `FInv`. -/
def StackInv : List FStackElem → Prop
  | [] => True
  | .constr c :: s => FInv c ∧ StackInv s
  | .nat _ :: s => StackInv s

/-- One fast pol operation computes the verified one on the decoded stack,
and keeps `FInv` on the stack. -/
theorem execFPolOne_eq (fdb : Std.HashMap Nat FConstr) (db : Std.HashMap Nat Constr)
    (hrel : DBRel fdb db) (hinv : DBInv fdb) (fs : List FStackElem) (hs : StackInv fs)
    (op : PBCatcher.PolOp) :
    (execFPolOne fdb fs op).map (·.map decElem) = execPolOne db (fs.map decElem) op ∧
      ∀ fs', execFPolOne fdb fs op = some fs' → StackInv fs' := by
  cases op with
  | pushId id =>
    simp only [execFPolOne, execPolOne]
    rw [← hrel id]
    cases h : fdb[id]? with
    | none => simp
    | some c => simp only [Option.map_some, List.map_cons, decElem, Option.some.injEq,
        forall_eq', StackInv]; exact ⟨trivial, hinv id c h, hs⟩
  | pushNat n => simp only [execFPolOne, execPolOne]; simp [decElem, StackInv, hs]
  | pushLitAxiom lit =>
    simp only [execFPolOne, execPolOne]
    cases PBCatcher.opbLitToPB lit with
    | error _ => simp
    | ok l =>
      simp only [Option.map_some, List.map_cons, decElem, litAxiomF_eq, Option.some.injEq,
        forall_eq', StackInv]
      exact ⟨trivial, litAxiomF_inv l, hs⟩
  | add =>
    rcases fs with _ | ⟨(c2 | n2), _ | ⟨(c1 | n1), rest⟩⟩ <;>
      simp only [execFPolOne, execPolOne, List.map_cons, List.map_nil, decElem] <;>
      try (simp; done)
    simp only [StackInv] at hs
    refine ⟨by simp [decElem, addFConstrs_eq c1 c2 hs.2.1.1], ?_⟩
    intro fs' h; cases h
    exact ⟨addFConstrs_inv c1 c2 hs.2.1 hs.1, hs.2.2⟩
  | mul =>
    rcases fs with _ | ⟨(c2 | n2), _ | ⟨(c1 | n1), rest⟩⟩ <;>
      simp only [execFPolOne, execPolOne, List.map_cons, List.map_nil, decElem] <;>
      try (simp; done)
    simp only [StackInv] at hs
    refine ⟨by simp [decElem, mulFConstr_eq], ?_⟩
    intro fs' h; cases h
    exact ⟨mulFConstr_inv c1 n2 hs.1, hs.2⟩
  | div =>
    rcases fs with _ | ⟨(c2 | n2), _ | ⟨(c1 | n1), rest⟩⟩ <;>
      simp only [execFPolOne, execPolOne, List.map_cons, List.map_nil, decElem] <;>
      try (simp; done)
    simp only [StackInv] at hs
    by_cases hk : n2 = 0
    · simp [hk]
    · simp only [hk, beq_iff_eq, ite_false]
      refine ⟨by simp [decElem, divFConstr_eq, normalizeFConstr_eq' c1 hs.1], ?_⟩
      intro fs' h; cases h
      exact ⟨divFConstr_inv _ n2 (normalizeFConstr_inv c1 hs.1), hs.2⟩
  | saturate =>
    rcases fs with _ | ⟨(c1 | n1), rest⟩ <;>
      simp only [execFPolOne, execPolOne, List.map_cons, List.map_nil, decElem] <;>
      try (simp; done)
    simp only [StackInv] at hs
    refine ⟨by simp [decElem, saturateFConstr_eq, normalizeFConstr_eq' c1 hs.1], ?_⟩
    intro fs' h; cases h
    exact ⟨saturateFConstr_inv _ (normalizeFConstr_inv c1 hs.1), hs.2⟩
  | weaken varName =>
    rcases fs with _ | ⟨(c1 | n1), rest⟩ <;>
      simp only [execFPolOne, execPolOne, List.map_cons, List.map_nil, decElem] <;>
      try (simp; done)
    simp only [StackInv] at hs
    by_cases hx : varName.startsWith "x" = true
    · simp only [hx, ite_true]
      cases hn : (varName.drop 1).toString.toNat? with
      | none => simp
      | some n =>
        by_cases hp : n > 0
        · simp only [hp, ite_true]
          refine ⟨by simp [decElem, weakenFConstr_eq _ (normalizeFConstr_inv c1 hs.1).1,
            normalizeFConstr_eq' c1 hs.1], ?_⟩
          intro fs' h; cases h
          exact ⟨weakenFConstr_inv _ (normalizeFConstr_inv c1 hs.1) _, hs.2⟩
        · simp [hp]
    · simp [hx]
  | lowerRhs =>
    rcases fs with _ | ⟨(c2 | n2), _ | ⟨(c1 | n1), rest⟩⟩ <;>
      simp only [execFPolOne, execPolOne, List.map_cons, List.map_nil, decElem] <;>
      try (simp; done)
    simp only [StackInv] at hs
    refine ⟨by simp [decElem, lowerRhs_eq, normalizeFConstr_eq' c1 hs.1], ?_⟩
    intro fs' h; cases h
    exact ⟨lowerRhs_inv _ n2 (normalizeFConstr_inv c1 hs.1), hs.2⟩
  | divVar =>
    rcases fs with _ | ⟨(c2 | n2), _ | ⟨(c1 | n1), rest⟩⟩ <;>
      simp only [execFPolOne, execPolOne, List.map_cons, List.map_nil, decElem] <;>
      try (simp; done)
    simp only [StackInv] at hs
    by_cases hk : n2 = 0
    · simp [hk]
    · simp only [hk, beq_iff_eq, ite_false]
      refine ⟨by simp [decElem, cgDivFConstr_eq _ (normalizeFConstr_inv c1 hs.1).1, normalizeFConstr_eq' c1 hs.1], ?_⟩
      intro fs' h; cases h
      exact ⟨cgDivFConstr_inv _ (normalizeFConstr_inv c1 hs.1) n2, hs.2⟩
  | mir =>
    rcases fs with _ | ⟨(c2 | n2), _ | ⟨(c1 | n1), rest⟩⟩ <;>
      simp only [execFPolOne, execPolOne, List.map_cons, List.map_nil, decElem] <;>
      try (simp; done)
    simp only [StackInv] at hs
    by_cases hk : n2 = 0
    · simp [hk]
    · simp only [hk, beq_iff_eq, ite_false]
      refine ⟨by simp [decElem, mirFConstr_eq _ (normalizeFConstr_inv c1 hs.1).1, normalizeFConstr_eq' c1 hs.1], ?_⟩
      intro fs' h; cases h
      exact ⟨mirFConstr_inv _ (normalizeFConstr_inv c1 hs.1) n2, hs.2⟩
  | mirVar =>
    rcases fs with _ | ⟨(c2 | n2), _ | ⟨(c1 | n1), rest⟩⟩ <;>
      simp only [execFPolOne, execPolOne, List.map_cons, List.map_nil, decElem] <;>
      try (simp; done)
    simp only [StackInv] at hs
    by_cases hk : n2 = 0
    · simp [hk]
    · simp only [hk, beq_iff_eq, ite_false]
      refine ⟨by simp [decElem, mirVarFConstr_eq _ (normalizeFConstr_inv c1 hs.1).1, normalizeFConstr_eq' c1 hs.1], ?_⟩
      intro fs' h; cases h
      exact ⟨mirVarFConstr_inv _ (normalizeFConstr_inv c1 hs.1) n2, hs.2⟩

/-- An operation with `weakVarOf? op = some v` is a weakening `xN w`. -/
theorem weakVarOf?_weaken {op : PBCatcher.PolOp} {v : Nat} (h : weakVarOf? op = some v) :
    ∃ name, op = .weaken name := by
  cases op <;> simp [weakVarOf?] at h
  exact ⟨_, rfl⟩

/-- A valid weakening on a constraint stack top is one `weakStepV`. -/
theorem execPolOne_weak {op : PBCatcher.PolOp} {v : Nat} (h : weakVarOf? op = some v)
    (db : Std.HashMap Nat Constr) (C : Constr) (st : List StackElem) :
    execPolOne db (.constr C :: st) op = some (.constr (weakStepV C v) :: st) := by
  obtain ⟨name, rfl⟩ := weakVarOf?_weaken h
  simp only [weakVarOf?] at h
  simp only [execPolOne]
  split at h
  · rename_i hx
    simp only [hx, ite_true]
    split at h
    · rename_i n hn
      rw [hn]
      split at h
      · rename_i hp
        simp only [hp, ite_true, Option.some.injEq] at h ⊢
        subst h; rfl
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The verified machine runs a block of valid weakenings as the fold of
`weakStepV` over their variables. -/
theorem execPolOps_weakRun (db : Std.HashMap Nat Constr) :
    ∀ (ws r : List PBCatcher.PolOp) (C : Constr) (st : List StackElem),
      (∀ o ∈ ws, (weakVarOf? o).isSome = true) →
      execPolOps db (ws ++ r) (.constr C :: st) =
        execPolOps db r (.constr ((ws.filterMap weakVarOf?).foldl weakStepV C) :: st)
  | [], _, _, _, _ => rfl
  | o :: ws, r, C, st, h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h o List.mem_cons_self)
    simp only [List.cons_append, execPolOps, execPolOne_weak hv, List.filterMap_cons, hv,
      List.foldl_cons]
    exact execPolOps_weakRun db ws r _ st (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))

theorem execFPolOps_eq (fdb : Std.HashMap Nat FConstr) (db : Std.HashMap Nat Constr)
    (hrel : DBRel fdb db) (hinv : DBInv fdb) :
    ∀ (ops : List PBCatcher.PolOp) (fs : List FStackElem), StackInv fs →
      (execFPolOps fdb ops fs).map (·.map decElem) = execPolOps db ops (fs.map decElem) ∧
        ∀ fs', execFPolOps fdb ops fs = some fs' → StackInv fs'
  | [], fs, hs => by
    simp only [execFPolOps, execPolOps, Option.map_some, true_and]
    intro fs' h; cases h; exact hs
  | op :: rest, fs, hs => by
    cases hw : weakVarOf? op with
    | none =>
      obtain ⟨e1, e2⟩ := execFPolOne_eq fdb db hrel hinv fs hs op
      rw [execFPolOps, hw]
      simp only [execPolOps]
      rw [← e1]
      cases h : execFPolOne fdb fs op with
      | none => simp
      | some fs1 =>
        simp only [Option.map_some]
        exact execFPolOps_eq fdb db hrel hinv rest fs1 (e2 fs1 h)
    | some v =>
      obtain ⟨name, rfl⟩ := weakVarOf?_weaken hw
      rcases fs with _ | ⟨(c | n), st⟩
      · rw [execFPolOps, hw]
        simp [execPolOps, execPolOne]
      · simp only [StackInv] at hs
        rw [execFPolOps, hw]
        dsimp only
        have hsplit := (List.takeWhile_append_dropWhile
          (p := fun o => (weakVarOf? o).isSome) (l := rest)).symm
        have hall : ∀ o ∈ PBCatcher.PolOp.weaken name ::
            rest.takeWhile (fun o => (weakVarOf? o).isSome), (weakVarOf? o).isSome = true := by
          intro o ho
          rcases List.mem_cons.mp ho with rfl | ho
          · simp [hw]
          · exact List.all_eq_true.mp List.all_takeWhile o ho
        obtain ⟨r1, r2⟩ := weakenRunF_rel c hs.1 v
          ((rest.takeWhile (fun o => (weakVarOf? o).isSome)).filterMap weakVarOf?)
        have hr := execPolOps_weakRun db _ (rest.dropWhile (fun o => (weakVarOf? o).isSome))
          (fromFConstr c) (st.map decElem) hall
        rw [List.cons_append, ← hsplit, List.filterMap_cons, hw, ← r1] at hr
        simp only [List.map_cons, decElem]
        rw [hr]
        have ih := execFPolOps_eq fdb db hrel hinv
          (rest.dropWhile (fun o => (weakVarOf? o).isSome))
          (.constr (weakenRunF c v
            ((rest.takeWhile (fun o => (weakVarOf? o).isSome)).filterMap weakVarOf?)) :: st)
          ⟨r2, hs.2⟩
        simpa only [List.map_cons, decElem] using ih
      · rw [execFPolOps, hw]
        simp [execPolOps, execPolOne, decElem]
termination_by ops _ _ => ops.length
decreasing_by
  all_goals simp_wf
  all_goals
    have := (List.dropWhile_suffix (l := rest) (fun o => (weakVarOf? o).isSome)).length_le
    omega

/-- **(d)** The fast pol evaluation computes the verified one under the
database relation (same failures, result related by `fromFConstr`), and its
result satisfies `FInv`. -/
theorem execFPolRPNBool_eq (ops : List PBCatcher.PolOp) (fdb : Std.HashMap Nat FConstr)
    (db : Std.HashMap Nat Constr) (hrel : DBRel fdb db) (hinv : DBInv fdb) :
    (execFPolRPNBool ops fdb).map fromFConstr = execPolRPNBool ops db ∧
      ∀ c, execFPolRPNBool ops fdb = some c → FInv c := by
  obtain ⟨e1, e2⟩ := execFPolOps_eq fdb db hrel hinv ops [] trivial
  simp only [List.map_nil] at e1
  unfold execFPolRPNBool execPolRPNBool
  rw [← e1]
  cases h : execFPolOps fdb ops [] with
  | none => simp
  | some fs =>
    have hs := e2 fs h
    simp only [Option.map_some]
    rcases fs with _ | ⟨(c | n), _ | ⟨e, rest⟩⟩ <;> simp [decElem]
    simp only [StackInv] at hs
    exact hs.1

/-- The database entry of a `pol` step: the normalized result. -/
theorem execFPolRPNBool_norm (ops : List PBCatcher.PolOp) (fdb : Std.HashMap Nat FConstr)
    (db : Std.HashMap Nat Constr) (hrel : DBRel fdb db) (hinv : DBInv fdb) :
    (execFPolRPNBool ops fdb).map (fun c => fromFConstr (normalizeFConstr c)) =
      (execPolRPNBool ops db).map normalizeConstr ∧
      ∀ c, execFPolRPNBool ops fdb = some c → FInv (normalizeFConstr c) := by
  obtain ⟨e1, e2⟩ := execFPolRPNBool_eq ops fdb db hrel hinv
  refine ⟨?_, fun c h => normalizeFConstr_inv c (e2 c h)⟩
  rw [← e1]
  cases h : execFPolRPNBool ops fdb with
  | none => rfl
  | some c => simp only [Option.map_some, normalizeFConstr_eq' c (e2 c h)]

/-! ### Syntactic implication -/

theorem coeffOf_append_single (l : Sat.PB.Literal) (L : List Term) (t : Term) :
    coeffOf l (L ++ [t]) = (coeffOf l L).or (if t.2 == l then some t.1 else none) := by
  induction L with
  | nil => obtain ⟨a, l'⟩ := t; simp [coeffOf]
  | cons u L ih =>
    obtain ⟨a, l'⟩ := u
    simp only [List.cons_append, coeffOf]
    split
    · rfl
    · exact ih

theorem impCostSum_append_single (T : List Term) (B : Nat) (L : List Term) (s : Nat)
    (l : Sat.PB.Literal) :
    impCostSum T B (L ++ [(s, l)]) = impCostSum T B L + impCost T B s l := by
  induction L with
  | nil => simp [impCostSum]
  | cons u L ih =>
    obtain ⟨a, l'⟩ := u
    simp only [List.cons_append, impCostSum, ih]; omega

private theorem forIn_id_eq_foldl {α β : Type} (L : List α) (b : β)
    (f : α → β → Id (ForInStep β)) (g : β → α → β)
    (h : ∀ a b, f a b = pure (ForInStep.yield (g b a))) :
    forIn L b f = pure (L.foldl g b) := by
  have hf : f = fun a b => pure (ForInStep.yield (g b a)) := funext fun a => funext (h a)
  subst hf
  exact List.forIn_pure_yield_eq_foldl ..

/-- The fast implication test equals the verified one. Neither tests the
source's literals for repetition, so only the sizes of the arrays matter. -/
theorem impliesSyntacticF_eq (S T : FConstr) (hS : FWF S) (hT : FWF T) :
    impliesSyntacticF S T = impliesSyntactic (fromFConstr S) (fromFConstr T) := by
  have hSw : S.coeffs.size = S.lits.size := hS
  have hTw : T.coeffs.size = T.lits.size := hT
  unfold impliesSyntacticF impliesSyntactic
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  rw [fromFConstr_degree, fromFConstr_degree, ← coeffSum_eq]
  by_cases hB : T.degree = 0
  · simp [hB]
  · by_cases hC : S.coeffSum < S.degree
    · simp [hB, hC]
    · simp only [hB, hC, beq_iff_eq, ite_false, decide_false]
      have hB' : (T.degree == 0) = false := by simpa using hB
      rw [hB', Bool.false_or, Bool.false_or]
      generalize hTT : (fromFConstr T).terms = TT
      have hTT' : TT = decA T.coeffs T.lits := by rw [← hTT, fromFConstr_terms, decA_range']; rfl
      generalize hM : List.foldl (fun (b : Std.HashMap Nat Nat) (a : Nat) =>
        if (!b.contains T.lits[a]!) = true then b.insert T.lits[a]! T.coeffs[a]! else b) ∅
        (List.range' 0 T.lits.size) = tmap
      have HM : ∀ l, tmap[l]? = coeffOf (litOfCode l) TT := by
        have H := normFoldl_range'_inv (fun k (b : Std.HashMap Nat Nat) =>
            ∀ l, b[l]? = coeffOf (litOfCode l) (TT.take k))
          (fun (b : Std.HashMap Nat Nat) (a : Nat) =>
            if (!b.contains T.lits[a]!) = true then b.insert T.lits[a]! T.coeffs[a]! else b)
          0 T.lits.size ∅ (fun l => by simp [coeffOf])
          (by
            intro k b _ hk hb l
            have hkT : k < TT.length := by rw [hTT']; simp; omega
            rw [take_succ_getElem TT k hkT, coeffOf_append_single]
            have hTk : TT[k] = (T.coeffs[k]!, litOfCode T.lits[k]!) := by subst hTT'; simp
            rw [hTk]
            simp only [litOfCode_beq]
            split
            · rename_i hc
              have hn : b[T.lits[k]!]? = none := by
                simp only [Bool.not_eq_true', Std.HashMap.contains_eq_isSome_getElem?] at hc
                simpa using hc
              rw [Std.HashMap.getElem?_insert, ← hb]
              by_cases hl : T.lits[k]! = l
              · subst hl; rw [hn]; simp
              · simp [hl]
            · rename_i hc
              have hs : (b[T.lits[k]!]?).isSome := by
                simp only [Bool.not_eq_true', Bool.not_eq_false,
                  Std.HashMap.contains_eq_isSome_getElem?] at hc
                exact hc
              rw [← hb]
              by_cases hl : T.lits[k]! = l
              · subst hl
                cases h' : b[T.lits[k]!]? with
                | none => rw [h'] at hs; cases hs
                | some x => rfl
              · simp [hl])
        intro l
        rw [← hM, H l, Nat.zero_add, List.take_of_length_le (by rw [hTT']; simp [hTw])]
      generalize hSS : (fromFConstr S).terms = SS
      have hSS' : SS = decA S.coeffs S.lits := by rw [← hSS, fromFConstr_terms, decA_range']; rfl
      have hSk : ∀ k (hk : k < SS.length), SS[k] = (S.coeffs[k]!, litOfCode S.lits[k]!) := by
        intro k hk; subst hSS'; simp
      have hSl : SS.length = S.lits.size := by rw [hSS']; simp [hSw]
      have hcost : ∀ k, k < S.lits.size → impCostSum TT T.degree (SS.take (k + 1)) =
          impCostSum TT T.degree (SS.take k) + (match tmap[S.lits[k]!]? with
            | none => S.coeffs[k]!
            | some t => if t < S.coeffs[k]! ∧ t < T.degree then S.coeffs[k]! - t else 0) := by
        intro k hk
        rw [take_succ_getElem SS k (by omega), hSk, impCostSum_append_single, HM]
        rfl
      let g : Nat → Nat → Nat := fun r i => match tmap[S.lits[i]!]? with
        | none => r + S.coeffs[i]!
        | some t => if t < S.coeffs[i]! ∧ t < T.degree then r + (S.coeffs[i]! - t) else r
      rw [forIn_id_eq_foldl _ _ _ g (by
        intro i r
        simp only [g]
        cases tmap[S.lits[i]!]? with
        | none => rfl
        | some t => simp)]
      have H := normFoldl_range'_inv (fun k (b : Nat) => b = impCostSum TT T.degree (SS.take k))
        g 0 S.lits.size 0 (by simp [impCostSum])
        (by
          intro k b _ hk hb
          simp only [g] at hb ⊢
          rw [hcost k (by omega), hb]
          cases tmap[S.lits[k]!]? with
          | none => rfl
          | some t =>
            dsimp only
            by_cases ht : t < S.coeffs[k]! ∧ t < T.degree
            · rw [ite_eq_left ht, ite_eq_left ht]
            · rw [ite_eq_right ht, ite_eq_right ht, Nat.add_zero])
      simp only [Nat.zero_add] at H
      rw [List.take_of_length_le (by omega)] at H
      show decide (T.degree + List.foldl g 0 (List.range' 0 S.lits.size) ≤ S.degree) = _
      rw [H]

/-- The `ia` test of the step loop. -/
theorem impliesSyntacticF_ia (S : FConstr) (hS : FInv S) (T0 : Constr) :
    impliesSyntacticF (normalizeFConstr S) (normalizeFConstr (toFConstr T0)) =
      impliesSyntactic (normalizeConstr (fromFConstr S)) (normalizeConstr T0) := by
  rw [impliesSyntacticF_eq _ _ (normalizeFConstr_inv S hS).1
    (normalizeFConstr_inv _ (toFConstr_inv T0)).1, normalizeFConstr_eq' S hS,
    normalizeFConstr_toFConstr]

/-! ### Keys of the normalized-constraint index -/

theorem map_enc_inj : ∀ (L1 L2 : List Term),
    L1.map (fun t => (t.1, encLit t.2)) = L2.map (fun t => (t.1, encLit t.2)) → L1 = L2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, l) :: L1, (b, m) :: L2, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, litCode_inj h2, map_enc_inj L1 L2 h3]

/-- The key comparator on literal codes is the comparator of `constrMatchNorm`. -/
theorem litCode_lt_eq (a b : Sat.PB.Literal) :
    decide (litCode a < litCode b) =
      (Sat.PB.Literal.var a < Sat.PB.Literal.var b ||
        (Sat.PB.Literal.var a == Sat.PB.Literal.var b &&
          match a, b with
          | .pos _, .neg _ => true
          | _, _ => false)) := by
  cases a <;> cases b <;> rw [Bool.eq_iff_iff, decide_eq_true_iff] <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] <;>
    simp only [litCode, Sat.PB.Literal.var, Bool.false_eq_true, and_false, and_true,
      or_false] <;> omega

theorem constrKey_eq_sort (c : Constr) :
    constrKey c = (c.degree, (c.terms.mergeSort fun a b =>
      Sat.PB.Literal.var a.2 < Sat.PB.Literal.var b.2 ||
      (Sat.PB.Literal.var a.2 == Sat.PB.Literal.var b.2 &&
       match a.2, b.2 with
       | .pos _, .neg _ => true
       | _, _ => false)).map (fun t => (t.1, encLit t.2))) := by
  unfold constrKey
  rw [List.map_mergeSort]
  intro a _ b _
  exact (litCode_lt_eq a.2 b.2).symm

/-- Two constraints have equal index keys iff `constrMatchNorm` accepts them
(no normalization hypothesis needed: both sort with the same order). -/
theorem constrKey_eq_iff (c1 c2 : Constr) :
    constrKey c1 = constrKey c2 ↔ constrMatchNorm c1 c2 = true := by
  rw [constrKey_eq_sort, constrKey_eq_sort]
  unfold constrMatchNorm
  simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := map_enc_inj _ _ h2
    refine ⟨⟨h1, ?_⟩, h3⟩
    have := congrArg List.length h3
    simpa using this
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, congrArg (List.map _) h3⟩

/-! ### Database helpers -/

theorem DBRel_insert {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (h : DBRel fdb db) (k : Nat) (fc : FConstr) :
    DBRel (fdb.insert k fc) (db.insert k (fromFConstr fc)) := by
  intro id
  rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
  split
  · rfl
  · exact h id

theorem DBInv_insert {fdb : Std.HashMap Nat FConstr} (h : DBInv fdb) (k : Nat) (fc : FConstr)
    (hc : FInv fc) : DBInv (fdb.insert k fc) := by
  intro id c hid
  rw [Std.HashMap.getElem?_insert] at hid
  split at hid
  · cases hid; exact hc
  · exact h id c hid

theorem DBInv_erase {fdb : Std.HashMap Nat FConstr} (h : DBInv fdb) (k : Nat) :
    DBInv (fdb.erase k) := by
  intro id c hid
  rw [Std.HashMap.getElem?_erase] at hid
  split at hid
  · cases hid
  · exact h id c hid

theorem DBRel_filter {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (h : DBRel fdb db) (p : Nat → Bool) :
    DBRel (fdb.filter fun id _ => p id) (db.filter fun id _ => p id) := by
  intro id
  rw [Std.HashMap.getElem?_filter', Std.HashMap.getElem?_filter', ← h id]
  cases fdb[id]? with
  | none => rfl
  | some x => simp only [Option.map_some, Option.filter]; split <;> rfl

theorem DBInv_filter {fdb : Std.HashMap Nat FConstr} (h : DBInv fdb) (p : Nat → Bool) :
    DBInv (fdb.filter fun id _ => p id) := by
  intro id c hid
  rw [Std.HashMap.getElem?_filter'] at hid
  cases h' : fdb[id]? with
  | none => rw [h'] at hid; cases hid
  | some c' =>
    rw [h'] at hid
    simp only [Option.filter] at hid
    split at hid
    · cases hid; exact h id _ h'
    · cases hid

theorem DBRel_foldl_erase {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (h : DBRel fdb db) (ids : List Nat) :
    DBRel (ids.foldl (fun db id => db.erase id) fdb) (ids.foldl (fun db id => db.erase id) db) := by
  induction ids generalizing fdb db with
  | nil => exact h
  | cons x _ ih => exact ih (DBRel_erase h x)

theorem DBInv_foldl_erase {fdb : Std.HashMap Nat FConstr} (h : DBInv fdb) (ids : List Nat) :
    DBInv (ids.foldl (fun db id => db.erase id) fdb) := by
  induction ids generalizing fdb with
  | nil => exact h
  | cons x _ ih => exact ih (DBInv_erase h x)

/-- `mkFDBRec` mirrors `mkDBRec`. -/
theorem mkFDBRec_rel : ∀ (L : List Constr) (i : Nat), DBRel (mkFDBRec L i) (mkDBRec L i) ∧
    DBInv (mkFDBRec L i)
  | [], _ => ⟨fun id => by simp [mkFDBRec, mkDBRec], fun id c h => by simp [mkFDBRec] at h⟩
  | c :: L, i => by
    obtain ⟨h1, h2⟩ := mkFDBRec_rel L (i + 1)
    simp only [mkFDBRec, mkDBRec]
    have := DBRel_insert h1 i (toFConstr c)
    rw [fromFConstr_toFConstr] at this
    exact ⟨this, DBInv_insert h2 i _ (toFConstr_inv c)⟩

/-- `insertAllF` mirrors `insertAll`. -/
theorem insertAllF_rel : ∀ (L : List Constr) (fdb : Std.HashMap Nat FConstr)
    (db : Std.HashMap Nat Constr) (i : Nat), DBRel fdb db → DBInv fdb →
    DBRel (insertAllF fdb i L) (insertAll db i L) ∧ DBInv (insertAllF fdb i L)
  | [], _, _, _, h1, h2 => ⟨h1, h2⟩
  | c :: L, fdb, db, i, h1, h2 => by
    simp only [insertAllF, insertAll]
    have := DBRel_insert h1 i (toFConstr c)
    rw [fromFConstr_toFConstr] at this
    exact insertAllF_rel L _ _ (i + 1) this (DBInv_insert h2 i _ (toFConstr_inv c))

theorem mkDBRec_get : ∀ (L : List Constr) (i id : Nat),
    (mkDBRec L i)[id]? = if i ≤ id then L[id - i]? else none
  | [], i, id => by simp [mkDBRec]
  | c :: L, i, id => by
    simp only [mkDBRec]
    rw [Std.HashMap.getElem?_insert, mkDBRec_get L (i + 1) id]
    by_cases h1 : i = id
    · subst h1; simp
    · simp only [beq_iff_eq, h1, ite_false]
      by_cases h2 : i + 1 ≤ id
      · rw [ite_eq_left h2, ite_eq_left (by omega), show id - i = (id - (i + 1)) + 1 by omega]
        simp
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem fromConstrs_fold (g : Constr → FConstr) : ∀ (L : List Constr)
    (db0 : Std.HashMap Nat FConstr) (i0 id : Nat),
    (L.foldl (fun (x : Std.HashMap Nat FConstr × Nat) c => match x with
      | (db, i) => (db.insert i (g c), i + 1)) (db0, i0)).1[id]? =
      if i0 ≤ id ∧ id < i0 + L.length then (L[id - i0]?).map g else db0[id]?
  | [], db0, i0, id => by simp; omega
  | c :: L, db0, i0, id => by
    rw [List.foldl_cons]
    simp only
    rw [fromConstrs_fold g L _ (i0 + 1) id, Std.HashMap.getElem?_insert]
    by_cases h1 : i0 = id
    · subst h1; simp only [beq_self_eq_true, ite_true, List.length_cons]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp
    · simp only [beq_iff_eq, h1, ite_false, List.length_cons]
      by_cases h2 : i0 + 1 ≤ id ∧ id < i0 + 1 + L.length
      · rw [ite_eq_left h2, ite_eq_left (by omega), show id - i0 = (id - (i0 + 1)) + 1 by omega]
        simp
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- The initial databases of the two checkers are related. -/
theorem fromConstrs_rel (constrs : Array Constr) (numVars : Nat) (objective : Objective)
    (offset : Int) :
    DBRel (FBoolCheckState.fromConstrs constrs numVars objective offset).db
      (BoolCheckState.fromConstrs constrs numVars objective offset).db ∧
    DBInv (FBoolCheckState.fromConstrs constrs numVars objective offset).db := by
  simp only [FBoolCheckState.fromConstrs, BoolCheckState.fromConstrs]
  rw [← Array.foldl_toList]
  refine ⟨fun id => ?_, fun id c hc => ?_⟩
  · rw [fromConstrs_fold, mkDBRec_get]
    simp only [Std.HashMap.getElem?_empty]
    by_cases h : 1 ≤ id ∧ id < 1 + constrs.toList.length
    · rw [ite_eq_left h, ite_eq_left h.1, List.getElem?_map, Option.map_map]
      cases constrs.toList[id - 1]? with
      | none => rfl
      | some c => simp [normalizeFConstr_toFConstr]
    · rw [ite_eq_right h]
      by_cases h1 : 1 ≤ id
      · rw [ite_eq_left h1, List.getElem?_eq_none (by simp only [List.length_map, Array.length_toList] at h ⊢; omega)]; rfl
      · rw [ite_eq_right h1]; rfl
  · rw [fromConstrs_fold] at hc
    simp only [Std.HashMap.getElem?_empty] at hc
    split at hc
    · cases h : constrs.toList[id - 1]? with
      | none => rw [h] at hc; cases hc
      | some c' =>
        rw [h] at hc; cases hc
        exact normalizeFConstr_inv _ (toFConstr_inv c')
    · cases hc
/-! ### Other helpers of the step loop on constraints and databases -/

/-- `redGoalOfF` mirrors `redGoalOf` under the database relation. -/
theorem redGoalOfF_eq (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr) (obj : Objective)
    {goalDb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr} (hrel : DBRel goalDb db)
    (gid : String) : redGoalOfF subst C obj goalDb gid = redGoalOf subst C obj db gid := by
  unfold redGoalOfF redGoalOf
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · cases gid.toNat? with
        | none => rfl
        | some n => dsimp only; rw [← hrel n, Option.map_map]; rfl

theorem DBRel_contains {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) (id : Nat) : fdb.contains id = db.contains id := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, ← hrel id]
  cases fdb[id]? <;> rfl

theorem DBRel_mem_keys {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) (id : Nat) : id ∈ fdb.keys ↔ id ∈ db.keys := by
  rw [Std.HashMap.mem_keys, Std.HashMap.mem_keys, Std.HashMap.mem_iff_contains,
    Std.HashMap.mem_iff_contains, DBRel_contains hrel]

/-- Membership test over the keys (`allCoreF`, `allCore`). -/
theorem DBRel_keys_all {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) (f : Nat → Bool) : fdb.keys.all f = db.keys.all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun h x hx => h x ((DBRel_mem_keys hrel x).2 hx),
    fun h x hx => h x ((DBRel_mem_keys hrel x).1 hx)⟩

theorem foldl_insert_contains (L : List Nat) (s : Std.HashSet Nat) (id : Nat) :
    (L.foldl (fun s x => s.insert x) s).contains id = (id ∈ L || s.contains id) := by
  induction L generalizing s with
  | nil => simp
  | cons x L ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    by_cases h : x = id
    · subst h; simp
    · rw [beq_eq_false_iff_ne.mpr h, Bool.false_or]; simp [Ne.symm h]

/-- `allIdsF` mirrors `allIds` (same members). -/
theorem allIdsF_contains {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) (id : Nat) : (allIdsF fdb).contains id = (allIds db).contains id := by
  unfold allIdsF allIds
  rw [foldl_insert_contains, foldl_insert_contains]
  simp only [Std.HashSet.contains_empty, Bool.or_false]
  exact decide_eq_decide.mpr (DBRel_mem_keys hrel id)

/-- One step of the true-variable set of `checkSolutionValsF`. -/
def solStep (s : Std.HashSet Nat) (l : Sat.PB.Literal) : Std.HashSet Nat :=
  match l with
  | .pos i => s.insert i
  | .neg _ => s

/-- The literal value of `checkSolutionValsF`. -/
def solValF (tv : Std.HashSet Nat) (l : Sat.PB.Literal) : Nat :=
  match l with
  | .pos i => if tv.contains i = true then 1 else 0
  | .neg i => if tv.contains i = true then 0 else 1

/-- One step of the term-list evaluation of `checkSolutionValsF`. -/
def solEvalStep (tv : Std.HashSet Nat) (acc : Nat) (x : Sat.PB.Term) : Nat :=
  acc + x.fst * solValF tv x.snd

theorem solStep_contains (i : Nat) : ∀ (L : List Sat.PB.Literal) (s : Std.HashSet Nat),
    (L.foldl solStep s).contains i = (L.contains (.pos i) || s.contains i)
  | [], s => by simp
  | x :: L, s => by
    rw [List.foldl_cons, solStep_contains i L, List.contains_cons]
    cases x with
    | pos j =>
      simp only [solStep, Std.HashSet.contains_insert]
      by_cases h : j = i
      · subst h; simp
      · have e1 : (j == i) = false := beq_eq_false_iff_ne.mpr h
        have e2 : (Sat.PB.Literal.pos i == Sat.PB.Literal.pos j) = false :=
          beq_eq_false_iff_ne.mpr (fun e => h (by cases e; rfl))
        rw [e1, e2]; simp
    | neg j =>
      have e : (Sat.PB.Literal.pos i == Sat.PB.Literal.neg j) = false :=
        beq_eq_false_iff_ne.mpr (fun e => by cases e)
      simp only [solStep, e, Bool.false_or]

theorem solEval_eq (pl : List Sat.PB.Literal) : ∀ (ts : List Sat.PB.Term) (acc : Nat),
    ts.foldl (solEvalStep (pl.foldl solStep ∅)) acc = acc + Sat.PB.evalSum (solValuation pl) ts
  | [], acc => rfl
  | (a, l) :: ts, acc => by
    rw [List.foldl_cons, solEval_eq pl ts, Sat.PB.evalSum]
    have hv : solValF (pl.foldl solStep ∅) l = Sat.PB.evalLit (solValuation pl) l := by
      cases l <;> simp [solValF, solStep_contains, Sat.PB.evalLit, solValuation]
    simp only [solEvalStep, hv]
    omega

/-- `checkSolutionValsF` mirrors `checkSolutionVals`. -/
theorem checkSolutionValsF_eq (F : Array Constr) (obj curObj : Objective)
    (lits : List PBCatcher.OPBLit) :
    checkSolutionValsF F obj curObj lits = checkSolutionVals F obj curObj lits := by
  unfold checkSolutionValsF checkSolutionVals
  cases lits.mapM PBCatcher.opbLitToPB with
  | error _ => rfl
  | ok pl =>
    show (if (F.all fun c => decide (c.degree ≤
        c.terms.foldl (solEvalStep (pl.foldl solStep ∅)) 0)) = true then
      some (obj.foldl (solEvalStep (pl.foldl solStep ∅)) 0,
        curObj.foldl (solEvalStep (pl.foldl solStep ∅)) 0) else none) = _
    simp only [solEval_eq, Nat.zero_add]
    unfold formulaSatB constrSatB objVal
    rw [← Array.all_toList]
/-! ### Step-level combinations -/

/-- The `rup` test of the step loop. -/
theorem rup_step_eq (c : Constr) (hints : List PBCatcher.RupHint)
    {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr} (hrel : DBRel fdb db)
    (hinv : DBInv fdb) (nv : Nat) :
    verifyFRupBool (rupNegateF (toFConstr c)) hints fdb nv = verifyRupBool (rupNegate c) hints db nv := by
  rw [verifyFRupBool_eq _ _ _ _ _ (rupNegateF_inv _ (toFConstr_inv c)).1 hinv.wf hrel,
    rupNegateF_toFConstr]

/-- The degree test of `pbc`. -/
theorem pbc_test_eq (c : Constr) :
    ((toFConstr c).degree > (toFConstr c).coeffSum) = (c.degree > c.coeffSum) := by
  rw [coeffSum_eq, fromFConstr_toFConstr]; rfl

/-- The negated assumption of `pbc`. -/
theorem pbc_neg_eq (c : Constr) :
    fromFConstr (normalizeFConstr ((toFConstr c).negateWith (toFConstr c).coeffSum)) =
      normalizeConstr c.negate := by
  have h := negateWith_inv (toFConstr c) (toFConstr c).coeffSum (toFConstr_inv c)
  rw [normalizeFConstr_eq' _ h, negateWith_eq _ (toFConstr_inv c).1, fromFConstr_toFConstr]

theorem pbc_neg_inv (c : Constr) :
    FInv (normalizeFConstr ((toFConstr c).negateWith (toFConstr c).coeffSum)) :=
  normalizeFConstr_inv _ (negateWith_inv _ _ (toFConstr_inv c))

end PBCatcher.Reflect.Fast
