/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.ReflectFastRefine
import PBCatcher.NormalizeRefine

/-!
# The fast-path normalizer on `FConstr` equals the verified normalizer

`normalizeFConstr` (ReflectFast.lean) dispatches on the block flag `split`:
general normalization, identity on a block, or the linear two-block merge
`normalizeTwoBlocks`. This module proves the general case
(`normalizeGeneralF_eq`), the block case (`R_block`) and the two-block merge on
its literal codes (`twoBlocksDense_eq`), for well-formed input (`FWF`) whose
flag is truthful (`SplitInv`), with the sparse fallback of the merge as a
hypothesis (`twoBlocksWith_eq`). The renaming of sparse codes in
`normalizeTwoBlocks` and the assembly `normalizeFConstr_eq` are in
`FConstrRefine.lean`, which also proves that the output arrays have equal size.
-/

namespace PBCatcher.Reflect.Fast

open PBCatcher PBCatcher.NormRefine
open Sat.PB (Term)

-- duplicate of the instance in Reflect.lean (local here; Reflect.lean is not imported)
local instance : LawfulBEq Sat.PB.Literal where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;>
      simp only [BEq.beq, Sat.PB.instBEqLiteral.beq] at h <;>
      (try exact absurd h Bool.false_ne_true)
    all_goals exact congrArg _ (of_decide_eq_true h)
  rfl {a} := by
    cases a <;> simp only [BEq.beq, Sat.PB.instBEqLiteral.beq] <;>
      exact decide_eq_true trivial

theorem fromFConstr_dec (c : FConstr) : fromFConstr c = ⟨decA c.coeffs c.lits, c.degree⟩ := by
  rw [fromFConstr_eq]
  congr 1
  simp [decA, List.range_eq_range', termAt]

/-- The positions `[s, e)` of `c` form a block: no zero coefficient, no
repeated literal, no complementary pair. -/
def BlockOn (c : FConstr) (s e : Nat) : Prop :=
  (∀ p, s ≤ p → p < e → c.coeffs[p]! ≠ 0) ∧
  ∀ p q, s ≤ p → p < q → q < e → c.lits[q]! ≠ c.lits[p]! ∧ c.lits[q]! ≠ c.lits[p]! ^^^ 1

/-- The block flag is truthful (the invariant documented at `FConstr`). -/
def SplitInv (c : FConstr) : Prop :=
  c.split = 0 ∨ (c.split = c.coeffs.size ∧ BlockOn c 0 c.coeffs.size) ∨
  (0 < c.split ∧ c.split < c.coeffs.size ∧ BlockOn c 0 c.split ∧
    BlockOn c c.split c.coeffs.size)

/-- Invariant of a fast constraint: parallel arrays of equal size and a
truthful block flag. -/
def FInv (c : FConstr) : Prop := FWF c ∧ SplitInv c

/-- Every constraint of the fast database satisfies `FInv`. -/
def DBInv (fdb : Std.HashMap Nat FConstr) : Prop :=
  ∀ (id : Nat) c, fdb[id]? = some c → FInv c

theorem DBInv.wf {fdb : Std.HashMap Nat FConstr} (h : DBInv fdb) : DBWF fdb :=
  fun id c hc => (h id c hc).1

theorem normalizeGeneralF_eq (c : FConstr) (hwf : FWF c) :
    fromFConstr (normalizeGeneralF c) = normalizeConstr (fromFConstr c) := by
  rw [fromFConstr_dec c, normalizeConstr_eq_R]
  obtain ⟨_, e2, e3⟩ := normalizeArraysCore_eq c.coeffs c.lits c.degree hwf
  unfold normalizeGeneralF
  rw [fromFConstr_dec]
  dsimp only
  rw [show R (decA c.coeffs c.lits) c.degree =
    ⟨(R (decA c.coeffs c.lits) c.degree).terms, (R (decA c.coeffs c.lits) c.degree).degree⟩
    from rfl, ← e2, ← e3]

/-- On a block the verified normalizer is the identity. -/
theorem R_block (c : FConstr) (_hwf : FWF c) (hb : BlockOn c 0 c.coeffs.size) :
    R (decA c.coeffs c.lits) c.degree = ⟨decA c.coeffs c.lits, c.degree⟩ := by
  obtain ⟨hb1, hb2⟩ := hb
  apply R_fix
  · rw [findZeroIdx_none_iff]
    intro t ht
    rw [List.mem_iff_getElem] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    simp only [decA_length, decA_getElem, ne_eq] at hp ⊢
    exact hb1 p (Nat.zero_le _) hp
  · apply fvc_none
    intro p hp r hr hpr
    simp only [decA_length, decA_getElem, ne_eq] at hp hr ⊢
    rw [← litOfCode_xor]
    intro e
    exact (hb2 p r (Nat.zero_le _) hpr hr).2 (litOfCode_inj e)
  · apply flt_go_none _ _ _ 0 rfl
    intro p hp r hr hpr
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      ne_eq] at hp hr ⊢
    intro e
    exact (hb2 p r (Nat.zero_le _) hpr hr).1 (litOfCode_inj e)

/-! ### `normalizeTwoBlocks` -/

/-- A `for` loop over a range whose body either stops with a result
satisfying `Done` or continues with a state satisfying the invariant. -/
theorem forIn_range'_done {σ : Type} (P : Nat → σ → Prop) (Done : σ → Prop)
    (f : Nat → σ → Id (ForInStep σ)) (st m : Nat) (init : σ) (h0 : P st init)
    (hstep : ∀ k s, st ≤ k → k < st + m → P k s →
      (∃ d, f k s = pure (.done d) ∧ Done d) ∨ (∃ s', f k s = pure (.yield s') ∧ P (k + 1) s')) :
    Done (Id.run (forIn (List.range' st m) init f)) ∨
      P (st + m) (Id.run (forIn (List.range' st m) init f)) := by
  induction m generalizing st init with
  | zero => right; simpa using h0
  | succ m ih =>
    rw [List.range'_succ, List.forIn_cons]
    rcases hstep st init (Nat.le_refl _) (by omega) h0 with ⟨d, hd, hD⟩ | ⟨s', hs, hP⟩
    · left; rw [hd]; exact hD
    · rw [hs]
      have := ih (st + 1) s' hP (fun k s h1 h2 hk => hstep k s (by omega) (by omega) hk)
      rw [show st + 1 + m = st + (m + 1) by omega] at this
      exact this

theorem tb_maxLit (c : FConstr) (k : Nat) :
    c.lits[k]! ≤ List.foldl (fun r i => if c.lits[i]! > r then c.lits[i]! else r) 0
      (List.range' 0 c.coeffs.size) ∨ c.coeffs.size ≤ k := by
  by_cases hk : k < c.coeffs.size
  · left
    have H := normFoldl_range'_inv (fun j (r : Nat) => ∀ i, i < j → c.lits[i]! ≤ r)
      (fun r i => if c.lits[i]! > r then c.lits[i]! else r) 0 c.coeffs.size 0
      (fun i hi => absurd hi (Nat.not_lt_zero _))
      (fun j r _ _ hr i hi => by
        split
        · rename_i h
          by_cases hij : i = j
          · subst hij; exact Nat.le_refl _
          · have := hr i (by omega); omega
        · rename_i h
          by_cases hij : i = j
          · subst hij; omega
          · exact hr i (by omega))
    exact H k (by omega)
  · right; omega

/-- `idx` maps each literal of the second block to its position (else `n`). -/
def IdxSpec (c : FConstr) (L : Nat) (idx : Array Nat) : Prop :=
  idx.size = L ∧ ∀ l, l < L →
    (idx[l]! = c.coeffs.size ∧ ∀ j, c.split ≤ j → j < c.coeffs.size → c.lits[j]! ≠ l) ∨
    (c.split ≤ idx[l]! ∧ idx[l]! < c.coeffs.size ∧ c.lits[idx[l]!]! = l)

theorem tb_idx (c : FConstr) (L : Nat) (hL : ∀ k, k < c.coeffs.size → c.lits[k]! < L)
    (hs : c.split ≤ c.coeffs.size) :
    IdxSpec c L (List.foldl (fun r j => r.set! c.lits[j]! j) (Array.replicate L c.coeffs.size)
      (List.range' c.split (c.coeffs.size - c.split))) := by
  have H := normFoldl_range'_inv (fun k (idx : Array Nat) => idx.size = L ∧ ∀ l, l < L →
      (idx[l]! = c.coeffs.size ∧ ∀ j, c.split ≤ j → j < k → c.lits[j]! ≠ l) ∨
      (c.split ≤ idx[l]! ∧ idx[l]! < k ∧ c.lits[idx[l]!]! = l))
    (fun r j => r.set! c.lits[j]! j) c.split (c.coeffs.size - c.split)
    (Array.replicate L c.coeffs.size)
    ⟨by simp, fun l hl => Or.inl ⟨by simp [hl], fun j h1 h2 => absurd h2 (by omega)⟩⟩
    (fun k idx _ hk ⟨h1, h2⟩ => by
      refine ⟨by simp [h1], fun l hl => ?_⟩
      rw [natArr_getElem!_set!]
      by_cases he : c.lits[k]! = l
      · subst he
        right
        rw [ite_eq_left ⟨rfl, by rw [h1]; exact hL k (by omega)⟩]
        refine ⟨by omega, by omega, rfl⟩
      · rw [ite_eq_right (fun h => he h.1)]
        rcases h2 l hl with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
        · left
          refine ⟨e1, fun j hj1 hj2 => ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact he
          · exact e2 j hj1 (by omega)
        · right; exact ⟨e1, by omega, e3⟩)
  rw [show c.split + (c.coeffs.size - c.split) = c.coeffs.size by omega] at H
  exact H

theorem tb_rem0 (c : FConstr) :
    (List.foldl (fun r j => r.push c.coeffs[j]!) (Array.mkEmpty (c.coeffs.size - c.split))
      (List.range' c.split (c.coeffs.size - c.split))).size = c.coeffs.size - c.split ∧
    ∀ j, c.split ≤ j → j < c.coeffs.size →
      (List.foldl (fun r j => r.push c.coeffs[j]!) (Array.mkEmpty (c.coeffs.size - c.split))
        (List.range' c.split (c.coeffs.size - c.split)))[j - c.split]! = c.coeffs[j]! := by
  have H := normFoldl_range'_inv (fun k (rem : Array Nat) => rem.size = k - c.split ∧
      ∀ j, c.split ≤ j → j < k → rem[j - c.split]! = c.coeffs[j]!)
    (fun r j => r.push c.coeffs[j]!) c.split (c.coeffs.size - c.split)
    (Array.mkEmpty (c.coeffs.size - c.split))
    ⟨by simp [Array.mkEmpty], fun j h1 h2 => absurd h2 (by omega)⟩
    (fun k rem h0 hk ⟨h1, h2⟩ => by
      refine ⟨by simp [h1]; omega, fun j hj1 hj2 => ?_⟩
      rw [natArr_getElem!_push]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_left (by omega)]; exact h2 j hj1 (by omega))
  by_cases hs : c.split ≤ c.coeffs.size
  · rw [show c.split + (c.coeffs.size - c.split) = c.coeffs.size by omega] at H
    exact H
  · refine ⟨by simp [Array.mkEmpty], fun j h1 h2 => absurd h2 (by omega)⟩

theorem forIn_range'_done0 {σ : Type} (P : Nat → σ → Prop) (Done : σ → Prop)
    (f : Nat → σ → Id (ForInStep σ)) (m : Nat) (init : σ) (h0 : P 0 init)
    (hstep : ∀ k s, k < m → P k s →
      (∃ d, f k s = pure (.done d) ∧ Done d) ∨ (∃ s', f k s = pure (.yield s') ∧ P (k + 1) s')) :
    Done (Id.run (forIn (List.range' 0 m) init f)) ∨ P m (Id.run (forIn (List.range' 0 m) init f)) := by
  have := forIn_range'_done P Done f 0 m init h0 (fun k s _ hk hP => hstep k s (by omega) hP)
  simpa using this

theorem xor_xor_one (a : Nat) : a ^^^ 1 ^^^ 1 = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_symm_ne {a b : Nat} (h : a ≠ b ^^^ 1) : b ≠ a ^^^ 1 := by
  intro e; apply h; rw [e, xor_xor_one]

/-- Two distinct positions of a block carry neither the same nor complementary literals. -/
theorem blk_ne {c : FConstr} {s e : Nat} (hb : BlockOn c s e) {p q : Nat} (hp1 : s ≤ p)
    (hp2 : p < e) (hq1 : s ≤ q) (hq2 : q < e) (hpq : p ≠ q) :
    c.lits[q]! ≠ c.lits[p]! ∧ c.lits[q]! ≠ c.lits[p]! ^^^ 1 := by
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · exact hb.2 p q hp1 h hq2
  · obtain ⟨h1, h2⟩ := hb.2 q p hq1 h hp2
    exact ⟨Ne.symm h1, xor_symm_ne h2⟩

/-- What a second-block lookup answers for the literal `l`: `c.coeffs.size`
if `l` does not occur in the second block, else a position holding `l`. -/
def LookOk (c : FConstr) (look : Nat → Nat) (l : Nat) : Prop :=
  (look l = c.coeffs.size ∧ ∀ j, c.split ≤ j → j < c.coeffs.size → c.lits[j]! ≠ l) ∨
  (c.split ≤ look l ∧ look l < c.coeffs.size ∧ c.lits[look l]! = l)

/-- The lookup answers for every literal of the first block and for its
complement, the literals `normalizeTwoBlocksLook` asks for. -/
def LookSpec (c : FConstr) (look : Nat → Nat) : Prop :=
  ∀ k, k < c.split → LookOk c look c.lits[k]! ∧ LookOk c look (c.lits[k]! ^^^ 1)

theorem look_unique {c : FConstr} {look : Nat → Nat} {l : Nat} (hI : LookOk c look l)
    (hb2 : BlockOn c c.split c.coeffs.size) {j : Nat} (hj1 : c.split ≤ j)
    (hj2 : j < c.coeffs.size) (hjl : c.lits[j]! = l) : look l = j := by
  rcases hI with ⟨_, h⟩ | ⟨h1, h2, h3⟩
  · exact absurd hjl (h j hj1 hj2)
  · apply Classical.byContradiction; intro hne
    exact (blk_ne hb2 h1 h2 hj1 hj2 hne).1 (hjl.trans h3.symm)

/-- The index array of `normalizeTwoBlocksWith` is a lookup. -/
theorem idx_lookSpec (c : FConstr) (L : Nat) (idx : Array Nat) (hI : IdxSpec c L idx)
    (hL : ∀ k, k < c.split → c.lits[k]! + 1 < L) : LookSpec c (fun l => idx[l]!) := by
  intro k hk
  have h0 : c.lits[k]! < L := by have := hL k hk; omega
  have h1 : c.lits[k]! ^^^ 1 < L := by have := xor_one_le c.lits[k]!; have := hL k hk; omega
  exact ⟨hI.2 _ h0, hI.2 _ h1⟩

/-- The scan `twoScanPos` over the second block is a lookup. -/
theorem twoScanPos_ok (c : FConstr) (l : Nat) :
    ∀ j, c.split ≤ j → (∀ q, c.split ≤ q → q < j → c.lits[q]! ≠ l) →
      LookOk c (fun l => twoScanPos c.lits l c.coeffs.size j) l := by
  intro j
  induction j using twoScanPos.induct c.lits l c.coeffs.size with
  | case1 j hj he =>
    intro hs _
    right
    simp only
    rw [twoScanPos, dite_eq_left hj, ite_eq_left he]
    exact ⟨hs, hj, by simpa using he⟩
  | case2 j hj he ih =>
    intro hs hpre
    have hne : c.lits[j]! ≠ l := by simpa using he
    have := ih (by omega) (fun q h1 h2 => by
      by_cases hq : q = j
      · subst hq; exact hne
      · exact hpre q h1 (by omega))
    unfold LookOk at this ⊢
    simp only at this ⊢
    rw [twoScanPos, dite_eq_left hj, ite_eq_right he]
    exact this
  | case3 j hj =>
    intro _ hpre
    left
    simp only
    rw [twoScanPos, dite_eq_right hj]
    exact ⟨rfl, fun q h1 h2 => hpre q h1 (by omega)⟩

theorem twoScan_lookSpec (c : FConstr) :
    LookSpec c (fun l => twoScanPos c.lits l c.coeffs.size c.split) := fun _ _ =>
  ⟨twoScanPos_ok c _ c.split (Nat.le_refl _) (fun q h1 h2 => absurd h2 (by omega)),
   twoScanPos_ok c _ c.split (Nat.le_refl _) (fun q h1 h2 => absurd h2 (by omega))⟩

/-- Coefficient of the second-block term with the same literal as position `p` (or 0). -/
def mcoef (c : FConstr) (look : Nat → Nat) (p : Nat) : Nat :=
  if look c.lits[p]! ≠ c.coeffs.size then c.coeffs[look c.lits[p]!]! else 0

abbrev TBState := Option FConstr × Array Nat × Nat × Array Nat × Array Nat

/-- Invariant of the main loop of `normalizeTwoBlocks` after `k` first-block
positions, as long as no cancellation was blocked. `V` is the coefficient
array after the cancellations so far (zeros kept), the verified loop on it
gives `R0`; the second block is untouched except at complements of processed
literals; `rem` holds the unmerged second-block coefficients; the output so
far is the processed first-block survivors with their merged coefficients. -/
def TBInv (c : FConstr) (look : Nat → Nat) (R0 : Sat.PB.Constr) (k : Nat) (st : TBState) : Prop :=
  st.fst = none ∧ ∃ V : Array Nat, V.size = c.coeffs.size ∧
  (∀ p, k ≤ p → p < c.split → V[p]! = c.coeffs[p]!) ∧
  (∀ p, c.split ≤ p → p < c.coeffs.size → (∀ p', p' < k → c.lits[p']! ≠ c.lits[p]! ^^^ 1) →
    V[p]! = c.coeffs[p]!) ∧
  (∀ p, c.split ≤ p → p < c.coeffs.size → (∀ p', p' < k → c.lits[p']! = c.lits[p]! → V[p']! = 0) →
    st.2.1[p - c.split]! = V[p]!) ∧
  (∀ p, c.split ≤ p → p < c.coeffs.size → ∀ p', p' < k → c.lits[p']! = c.lits[p]! →
    V[p']! ≠ 0 → st.2.1[p - c.split]! = 0) ∧
  st.2.1.size = c.coeffs.size - c.split ∧
  R (decA V c.lits) st.2.2.1 = R0 ∧
  (∀ p q, p < k → p < q → q < c.coeffs.size → V[p]! ≠ 0 → V[q]! ≠ 0 →
    c.lits[q]! ≠ c.lits[p]! ^^^ 1) ∧
  st.2.2.2.1.size = st.2.2.2.2.size ∧
  decA st.2.2.2.1 st.2.2.2.2 = ((List.range k).filter (fun p => V[p]! != 0)).map
    (fun p => (V[p]! + mcoef c look p, litOfCode c.lits[p]!))

theorem out_step (V V' lits : Array Nat) (k : Nat) (g : Nat → Nat)
    (hV : ∀ p, p < k → V'[p]! = V[p]!) :
    ((List.range (k + 1)).filter (fun p => V'[p]! != 0)).map
      (fun p => (V'[p]! + g p, litOfCode lits[p]!)) =
    ((List.range k).filter (fun p => V[p]! != 0)).map (fun p => (V[p]! + g p, litOfCode lits[p]!)) ++
      (if V'[k]! ≠ 0 then [(V'[k]! + g k, litOfCode lits[k]!)] else []) := by
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  · rw [List.filter_congr (fun p hp => by rw [hV p (List.mem_range.mp hp)])]
    apply List.map_congr_left
    intro p hp
    rw [hV p (List.mem_range.mp (List.mem_filter.mp hp).1)]
  · by_cases h : V'[k]! = 0 <;> simp [h]

theorem decA_push2 (outC outL : Array Nat) (a l : Nat) (h : outC.size = outL.size) :
    (outC.push a).size = (outL.push l).size ∧
    decA (outC.push a) (outL.push l) = decA outC outL ++ [(a, litOfCode l)] :=
  ⟨by simp [h], decA_push _ _ _ _ h⟩

/-- Merging a list with distinct literals into another one with distinct literals. -/
theorem merge_two_aux : ∀ (n : Nat) (A B : List Term), B.length = n → (A.map (·.2)).Nodup →
    (B.map (·.2)).Nodup →
    B.foldl mstep A = A.map (fun t => (t.1 + sumOf t.2 B, t.2)) ++
      B.filter (fun t => !((A.map (·.2)).contains t.2)) := by
  intro n
  induction n with
  | zero =>
    intro A B h _ _
    rw [List.length_eq_zero_iff] at h; subst h
    simp [sumOf_nil]
  | succ n ihn =>
    intro A W hW hA hW'
    have hne : W ≠ [] := by intro e; subst e; simp at hW
    obtain ⟨B, t, rfl⟩ : ∃ B t, W = B ++ [t] :=
      ⟨W.dropLast, W.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    simp only [List.map_append, List.map_singleton, List.nodup_append, List.nodup_cons,
      List.not_mem_nil, List.nodup_nil, and_true, not_false_eq_true] at hW'
    obtain ⟨hB, -, hBt⟩ := hW'
    have htB : t.2 ∉ B.map (·.2) := fun h => hBt _ h _ (List.mem_singleton_self _) rfl
    rw [List.foldl_append, ihn A B (by simp at hW; omega) hA hB]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold mstep
    by_cases htA : t.2 ∈ A.map (·.2)
    · obtain ⟨s0, hs0, hs0t⟩ := List.mem_iff_getElem.mp htA
      simp only [List.getElem_map] at hs0t
      have hf : (A.map (fun t => (t.1 + sumOf t.2 B, t.2)) ++
          B.filter (fun t => !((A.map (·.2)).contains t.2))).findIdx? (fun u => u.2 == t.2) =
          some s0 := by
        rw [List.findIdx?_eq_some_iff_getElem]
        simp only [List.length_map] at hs0
        refine ⟨by simp; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by simpa using hs0)]; simp [hs0t]
        · intro j hj
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, beq_iff_eq]
          intro e
          have := nodup_getElem_inj hA (i := j) (j := s0) (by simp; omega) (by simpa using hs0)
            (by simpa using e.trans hs0t.symm)
          omega
      rw [hf]
      simp only
      simp only [List.length_map] at hs0
      rw [List.set_append_left _ _ (by simpa using hs0)]
      have hfilt : (B ++ [t]).filter (fun t => !((A.map (·.2)).contains t.2)) =
          B.filter (fun t => !((A.map (·.2)).contains t.2)) := by
        rw [List.filter_append]; simp [htA]
      rw [hfilt]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_set, List.getElem_map]
        split
        · rename_i hk; subst hk
          have e1 : (A.map (fun t => (t.1 + sumOf t.2 B, t.2)) ++
              B.filter (fun t => !((A.map (·.2)).contains t.2)))[s0]! =
              (A[s0].1 + sumOf A[s0].2 B, A[s0].2) := by
            rw [getElem!_pos (A.map (fun t => (t.1 + sumOf t.2 B, t.2)) ++
              B.filter (fun t => !((A.map (·.2)).contains t.2))) s0
              (by simp only [List.length_append, List.length_map]; omega),
              List.getElem_append_left (by simp only [List.length_map]; omega)]
            simp
          rw [e1]
          simp [sumOf_append, sumOf_cons, sumOf_nil, hs0t]
          try omega
        · rename_i hk
          have hne : (A[k]'(by simpa using hk2)).2 ≠ t.2 := by
            intro e
            have := nodup_getElem_inj hA (i := k) (j := s0) (by simpa using hk2)
              (by simpa using hs0) (by simpa using e.trans hs0t.symm)
            omega
          rw [sumOf_append, sumOf_cons, sumOf_nil, ite_eq_right (Ne.symm hne)]
          simp
    · have hf : (A.map (fun t => (t.1 + sumOf t.2 B, t.2)) ++
          B.filter (fun t => !((A.map (·.2)).contains t.2))).findIdx? (fun u => u.2 == t.2) =
          none := by
        rw [List.findIdx?_eq_none_iff]
        intro u hu
        rw [beq_eq_false_iff_ne]
        rw [List.mem_append] at hu
        rcases hu with hu | hu
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          intro e; apply htA
          simp only at e
          rw [← e]
          exact List.mem_map_of_mem (f := fun x : Term => x.2) hv
        · intro e
          exact htB (e ▸ List.mem_map_of_mem (List.mem_filter.mp hu).1)
      rw [hf]
      simp only
      rw [List.filter_append, List.append_assoc]
      congr 1
      · apply List.map_congr_left
        intro u hu
        have : u.2 ≠ t.2 := fun e => htA (e ▸ List.mem_map_of_mem hu)
        rw [sumOf_append, sumOf_cons, sumOf_nil, ite_eq_right (Ne.symm this)]
        simp
      · simp [htA]

theorem merge_two (A B : List Term) (hA : (A.map (·.2)).Nodup) (hB : (B.map (·.2)).Nodup) :
    mergeFirst (A ++ B) = A.map (fun t => (t.1 + sumOf t.2 B, t.2)) ++
      B.filter (fun t => !((A.map (·.2)).contains t.2)) := by
  rw [mergeFirst, List.foldl_append, foldl_mstep_nodup A [] (by simp) hA, List.nil_append]
  exact merge_two_aux _ A B rfl hA hB

theorem filter_eq_single (L : List Nat) (hL : L.Nodup) (P : Nat → Bool) (x0 : Nat)
    (hx0 : x0 ∈ L) (hP0 : P x0 = true) (huniq : ∀ x ∈ L, P x = true → x = x0) :
    L.filter P = [x0] := by
  induction L with
  | nil => simp at hx0
  | cons x L ih =>
    simp only [List.nodup_cons] at hL
    by_cases hx : P x = true
    · have := huniq x (List.mem_cons_self ..) hx
      subst this
      rw [List.filter_cons, ite_eq_left hx, List.filter_eq_nil_iff.mpr]
      intro y hy hPy
      exact hL.1 (huniq y (List.mem_cons_of_mem _ hy) hPy ▸ hy)
    · rw [List.filter_cons, ite_eq_right hx]
      have hx0' : x0 ∈ L := by
        rcases List.mem_cons.mp hx0 with h | h
        · subst h; exact absurd hP0 hx
        · exact h
      exact ih hL.2 hx0' (fun y hy => huniq y (List.mem_cons_of_mem _ hy))

theorem sumOf_map_filter (L : List Nat) (f : Nat → Term) (q : Nat → Bool) (l : Sat.PB.Literal) :
    sumOf l ((L.filter q).map f) =
      ((L.filter (fun x => q x && (f x).2 == l)).map (fun x => (f x).1)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hq : q x = true
    · by_cases hl : (f x).2 = l
      · simp [hq, hl, sumOf_cons, ih]
      · simp [hq, hl, sumOf_cons, ih]
    · simp [hq, ih]

theorem final_fold (rem lits outC outL : Array Nat) (s n : Nat) (hsn : s ≤ n)
    (ho : outC.size = outL.size) :
    (List.foldl (fun (b : Array Nat × Array Nat) a =>
        if rem[a - s]! > 0 then ⟨b.fst.push rem[a - s]!, b.snd.push lits[a]!⟩ else ⟨b.fst, b.snd⟩)
      ⟨outC, outL⟩ (List.range' s (n - s))).fst.size =
    (List.foldl (fun (b : Array Nat × Array Nat) a =>
        if rem[a - s]! > 0 then ⟨b.fst.push rem[a - s]!, b.snd.push lits[a]!⟩ else ⟨b.fst, b.snd⟩)
      ⟨outC, outL⟩ (List.range' s (n - s))).snd.size ∧
    decA (List.foldl (fun (b : Array Nat × Array Nat) a =>
        if rem[a - s]! > 0 then ⟨b.fst.push rem[a - s]!, b.snd.push lits[a]!⟩ else ⟨b.fst, b.snd⟩)
      ⟨outC, outL⟩ (List.range' s (n - s))).fst
      (List.foldl (fun (b : Array Nat × Array Nat) a =>
        if rem[a - s]! > 0 then ⟨b.fst.push rem[a - s]!, b.snd.push lits[a]!⟩ else ⟨b.fst, b.snd⟩)
      ⟨outC, outL⟩ (List.range' s (n - s))).snd =
    decA outC outL ++ ((List.range' s (n - s)).filter (fun j => rem[j - s]! > 0)).map
      (fun j => (rem[j - s]!, litOfCode lits[j]!)) := by
  have H := normFoldl_range'_inv (fun k (b : Array Nat × Array Nat) =>
      b.fst.size = b.snd.size ∧ decA b.fst b.snd = decA outC outL ++
        ((List.range' s (k - s)).filter (fun j => rem[j - s]! > 0)).map
          (fun j => (rem[j - s]!, litOfCode lits[j]!)))
    (fun (b : Array Nat × Array Nat) a =>
        if rem[a - s]! > 0 then ⟨b.fst.push rem[a - s]!, b.snd.push lits[a]!⟩ else ⟨b.fst, b.snd⟩)
    s (n - s) ⟨outC, outL⟩ ⟨ho, by simp⟩
    (fun k b hk1 _ ⟨h1, h2⟩ => by
      have hr : List.range' s (k + 1 - s) = List.range' s (k - s) ++ [k] := by
        rw [show k + 1 - s = (k - s) + 1 by omega, List.range'_concat]
        simp; omega
      rw [hr, List.filter_append]
      split
      · rename_i hpos
        obtain ⟨e1, e2⟩ := decA_push2 b.fst b.snd rem[k - s]! lits[k]! h1
        refine ⟨e1, ?_⟩
        rw [e2, h2]
        simp [hpos]
      · rename_i hpos
        refine ⟨h1, ?_⟩
        rw [h2]
        simp [hpos])
  rw [show s + (n - s) = n by omega, show n - s = n - s from rfl] at H
  exact H

theorem map_filter_congr {L : List Nat} {P1 P2 : Nat → Bool} {g1 g2 : Nat → Term}
    (hP : ∀ x ∈ L, P1 x = P2 x) (hg : ∀ x ∈ L, P1 x = true → g1 x = g2 x) :
    (L.filter P1).map g1 = (L.filter P2).map g2 := by
  rw [List.filter_congr hP]
  apply List.map_congr_left
  intro x hx
  have hx' := List.mem_filter.mp hx
  exact hg x hx'.1 (by rw [hP x hx'.1]; exact hx'.2)

theorem nodup_map_of_inj {α β : Type} (f : α → β) (l : List α) (hl : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact hl.imp_of_mem (fun hx hy hne e => hne (hinj _ hx _ hy e))

/-- The second-block coefficient merged into a live first-block position is
the sum of the live second-block coefficients of its literal. -/
theorem sumOf_eq_mcoef (c : FConstr) (look : Nat → Nat) (V : Array Nat)
    (hI : LookSpec c look) (hb1 : BlockOn c 0 c.split) (hb2 : BlockOn c c.split c.coeffs.size)
    (hs : c.split ≤ c.coeffs.size)
    (Pb : ∀ p, c.split ≤ p → p < c.coeffs.size →
      (∀ p', p' < c.split → c.lits[p']! ≠ c.lits[p]! ^^^ 1) → V[p]! = c.coeffs[p]!)
    (p : Nat) (hp : p < c.split) :
    sumOf (litOfCode c.lits[p]!)
      (((List.range' c.split (c.coeffs.size - c.split)).filter (fun q => V[q]! != 0)).map
        (fun q => (V[q]!, litOfCode c.lits[q]!))) = mcoef c look p := by
  rw [sumOf_map_filter]
  unfold mcoef
  split
  · rename_i hne
    obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j, c.split ≤ j ∧ j < c.coeffs.size ∧ c.lits[j]! = c.lits[p]! ∧
        look (c.lits[p]!) = j := by
      rcases (hI p hp).1 with ⟨h, -⟩ | ⟨h1, h2, h3⟩
      · exact absurd h hne
      · exact ⟨_, h1, h2, h3, rfl⟩
    obtain ⟨hj3, hj4⟩ := hj3
    rw [hj4]
    have hVj : V[j]! = c.coeffs[j]! := by
      apply Pb j hj1 hj2
      intro p' hp' e
      rw [hj3] at e
      by_cases hpp : p' = p
      · subst hpp; exact xor_one_ne _ e.symm
      · exact (blk_ne hb1 (Nat.zero_le _) hp (Nat.zero_le _) hp' (Ne.symm hpp)).2 e
    have hcj : c.coeffs[j]! ≠ 0 := hb2.1 j hj1 hj2
    rw [filter_eq_single _ List.nodup_range' _ j (by simp; omega) ?_ ?_]
    · simp [hVj]
    · simp [hVj, hcj, hj3]
    · intro x hx hPx
      simp only [List.mem_range'] at hx
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hPx
      have hxl : c.lits[x]! = c.lits[p]! := litOfCode_inj hPx.2
      apply Classical.byContradiction; intro hxj
      exact (blk_ne hb2 hj1 hj2 (by omega) (by omega) (Ne.symm hxj)).1 (hxl.trans hj3.symm)
  · rename_i hne
    have hnone : ∀ j, c.split ≤ j → j < c.coeffs.size → c.lits[j]! ≠ c.lits[p]! := by
      rcases (hI p hp).1 with ⟨-, h⟩ | ⟨-, h2, -⟩
      · exact h
      · exact absurd (by omega) hne
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro x hx
      simp only [List.mem_range'] at hx
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_and]
      intro _ e
      exact hnone x (by omega) (by omega) (litOfCode_inj e)

/-- The two-block merge with any lookup that answers for the literals it
asks for computes the verified normalizer. -/
theorem twoBlocksLook_eq (look : Nat → Nat) (c : FConstr) (hwf : FWF c) (_h0 : 0 < c.split)
    (h1 : c.split < c.coeffs.size) (hb1 : BlockOn c 0 c.split)
    (hb2 : BlockOn c c.split c.coeffs.size) (hI : LookSpec c look) :
    fromFConstr (normalizeTwoBlocksLook look c) = normalizeConstr (fromFConstr c) := by
  have hwf' : c.coeffs.size = c.lits.size := hwf
  have hgen := normalizeGeneralF_eq c hwf
  rw [normalizeConstr_eq_R, fromFConstr_dec c] at hgen ⊢
  unfold normalizeTwoBlocksLook
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  have hR0 := tb_rem0 c
  generalize List.foldl (fun (r : Array Nat) j => r.push c.coeffs[j]!)
    (Array.mkEmpty (c.coeffs.size - c.split))
    (List.range' c.split (c.coeffs.size - c.split)) = rem0 at hR0 ⊢
  generalize hr : forIn (m := Id) (List.range' 0 c.split) _ _ = r
  have H : r.fst = some (normalizeGeneralF c) ∨
      TBInv c look (R (decA c.coeffs c.lits) c.degree) c.split r := by
    rw [← hr]
    refine forIn_range'_done0 (TBInv c look (R (decA c.coeffs c.lits) c.degree))
      (fun d => d.fst = some (normalizeGeneralF c)) _ _ _ ?_ ?_
    · refine ⟨rfl, c.coeffs, rfl, fun p _ _ => rfl, fun p _ _ _ => rfl,
        fun p hp1 hp2 _ => hR0.2 p hp1 hp2, fun p _ _ p' hp' => absurd hp' (Nat.not_lt_zero _),
        hR0.1, rfl, fun p q hp => absurd hp (Nat.not_lt_zero _), by simp [Array.mkEmpty],
        by simp [decA, Array.mkEmpty]⟩
    · intro k st hk hP
      obtain ⟨hnone, V, hVs, Pa, Pb, Pd1, Pd2, Prs, Pf, Pg, Po1, Po2⟩ := hP
      rcases st with ⟨fst, rem, deg, outC, outL⟩
      simp only at hnone Pd1 Pd2 Prs Pf Po1 Po2
      subst hnone
      have hkn : k < c.coeffs.size := by omega
      have hak : c.coeffs[k]! ≠ 0 := hb1.1 k (Nat.zero_le _) hk
      have hVk : V[k]! = c.coeffs[k]! := Pa k (Nat.le_refl _) hk
      have hprev : ∀ p', p' < k → c.lits[p']! ≠ c.lits[k]! ∧ c.lits[p']! ≠ c.lits[k]! ^^^ 1 :=
        fun p' hp' => blk_ne hb1 (Nat.zero_le _) hk (Nat.zero_le _) (by omega) (by omega)
      have hlater : ∀ q, k < q → q < c.split → c.lits[q]! ≠ c.lits[k]! ^^^ 1 :=
        fun q hq1 hq2 => (blk_ne hb1 (Nat.zero_le _) hk (Nat.zero_le _) hq2 (by omega)).2
      dsimp only
      split
      · -- the complement of literal k occurs in the second block, at j
        rename_i hA
        have hA' : look (c.lits[k]! ^^^ 1) ≠ c.coeffs.size := by simpa using hA
        obtain ⟨hj1, hj2, hj3⟩ : c.split ≤ look (c.lits[k]! ^^^ 1) ∧
            look (c.lits[k]! ^^^ 1) < c.coeffs.size ∧
            c.lits[look (c.lits[k]! ^^^ 1)]! = c.lits[k]! ^^^ 1 := by
          rcases (hI k hk).2 with ⟨h, -⟩ | h
          · exact absurd h hA'
          · exact h
        have hjuniq : ∀ q, c.split ≤ q → q < c.coeffs.size → c.lits[q]! = c.lits[k]! ^^^ 1 →
            q = look (c.lits[k]! ^^^ 1) := fun q h1 h2 h3 => (look_unique (hI k hk).2 hb2 h1 h2 h3).symm
        have hnolk : ∀ q, c.split ≤ q → q < c.coeffs.size → c.lits[q]! ≠ c.lits[k]! := by
          intro q h1q h2q e
          have hne : q ≠ look (c.lits[k]! ^^^ 1) := by
            intro e'; rw [← e', e] at hj3; exact xor_one_ne _ hj3.symm
          exact (blk_ne hb2 hj1 hj2 h1q h2q (Ne.symm hne)).2 (by rw [e, hj3, xor_xor_one])
        have hidxl : look (c.lits[k]!) = c.coeffs.size := by
          rcases (hI k hk).1 with ⟨h, -⟩ | ⟨h1', h2', h3'⟩
          · exact h
          · exact absurd h3' (hnolk _ h1' h2')
        generalize hJ : look (c.lits[k]! ^^^ 1) = j at hj1 hj2 hj3 hjuniq ⊢
        have hVj : V[j]! = c.coeffs[j]! :=
          Pb j hj1 hj2 (fun p' hp' => by rw [hj3, xor_xor_one]; exact (hprev p' hp').1)
        have hremj : rem[j - c.split]! = c.coeffs[j]! := by
          rw [Pd1 j hj1 hj2 (fun p' hp' e => absurd (e.trans hj3) (hprev p' hp').2), hVj]
        have hbj : c.coeffs[j]! ≠ 0 := hb2.1 j hj1 hj2
        have hkj : k < j := by omega
        simp only [hremj, hidxl, bne_self_eq_false, Bool.false_eq_true, ite_false]
        split
        · left; exact ⟨_, rfl, rfl⟩
        · rename_i hnb
          right; refine ⟨_, rfl, ?_⟩
          have hle : min c.coeffs[k]! c.coeffs[j]! ≤ deg := by omega
          have hfirst : ∀ q, k < q → q < j → V[q]! ≠ 0 → c.lits[q]! ≠ c.lits[k]! ^^^ 1 := by
            intro q hq1 hq2 _
            by_cases hqs : q < c.split
            · exact hlater q hq1 hqs
            · intro e
              have := hjuniq q (by omega) (by omega) e
              omega
          have hR := cancel_R V c.lits c.coeffs.size k j deg hVs hkj hj2 (by rw [hVk]; exact hak)
            (by rw [hVj]; exact hbj) (by rw [hj3]) hfirst Pg (by rw [hVk, hVj]; exact hle)
          rw [hVk, hVj] at hR
          have hV' : ∀ q, ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
              (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[q]! =
              if q = j then c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!
              else if q = k then c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]! else V[q]! := by
            intro q
            rw [natArr_getElem!_set!, natArr_getElem!_set!]
            simp only [natArr_size_set!, hVs]
            by_cases hqj : q = j
            · subst hqj; simp [hj2]
            · by_cases hqk : q = k
              · subst hqk; simp [hkn, hqj, Ne.symm hqj]
              · simp [Ne.symm hqj, Ne.symm hqk, hqj, hqk]
          have hrem' : ∀ p, c.split ≤ p → p < c.coeffs.size →
              (rem.set! (j - c.split) (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p - c.split]! =
              if p = j then c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]! else rem[p - c.split]! := by
            intro p hp1 hp2
            rw [natArr_getElem!_set!]
            by_cases hpj : p = j
            · subst hpj; simp [Prs]; omega
            · rw [ite_eq_right (by omega), ite_eq_right hpj]
          have Pa' : ∀ p, k + 1 ≤ p → p < c.split →
              ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
                (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p]! = c.coeffs[p]! := by
            intro p hp1 hp2
            rw [hV', ite_eq_right (by omega), ite_eq_right (by omega)]
            exact Pa p (by omega) hp2
          have Pb' : ∀ p, c.split ≤ p → p < c.coeffs.size →
              (∀ p', p' < k + 1 → c.lits[p']! ≠ c.lits[p]! ^^^ 1) →
              ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
                (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p]! = c.coeffs[p]! := by
            intro p hp1 hp2 hpre
            by_cases hpj : p = j
            · subst hpj
              exact absurd (by rw [hj3, xor_xor_one]) (hpre k (by omega))
            · rw [hV', ite_eq_right hpj, ite_eq_right (by omega)]
              exact Pb p hp1 hp2 (fun p' hp' => hpre p' (by omega))
          have hVlt : ∀ p', p' < k →
              ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
                (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p']! = V[p']! := by
            intro p' hp'
            rw [hV', ite_eq_right (by omega), ite_eq_right (by omega)]
          have Pd1' : ∀ p, c.split ≤ p → p < c.coeffs.size →
              (∀ p', p' < k + 1 → c.lits[p']! = c.lits[p]! →
                ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
                  (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p']! = 0) →
              (rem.set! (j - c.split) (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p - c.split]! =
              ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
                (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p]! := by
            intro p hp1 hp2 hpre
            rw [hrem' p hp1 hp2, hV']
            by_cases hpj : p = j
            · rw [ite_eq_left hpj, ite_eq_left hpj]
            · rw [ite_eq_right hpj, ite_eq_right hpj, ite_eq_right (by omega)]
              exact Pd1 p hp1 hp2 (fun p' hp' e => by
                rw [← hVlt p' hp']; exact hpre p' (by omega) e)
          have Pd2' : ∀ p, c.split ≤ p → p < c.coeffs.size → ∀ p', p' < k + 1 →
              c.lits[p']! = c.lits[p]! →
              ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
                (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p']! ≠ 0 →
              (rem.set! (j - c.split) (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p - c.split]! =
                0 := by
            intro p hp1 hp2 p' hp' e hv
            by_cases hpk : p' = k
            · subst hpk; exact absurd e.symm (hnolk p hp1 hp2)
            · have hpj : p ≠ j := by
                intro hpj; subst hpj
                exact (hprev p' (by omega)).2 (e.trans hj3)
              rw [hrem' p hp1 hp2, ite_eq_right hpj]
              exact Pd2 p hp1 hp2 p' (by omega) e (by rw [← hVlt p' (by omega)]; exact hv)
          have Prs' : (rem.set! (j - c.split)
              (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!)).size = c.coeffs.size - c.split := by
            rw [natArr_size_set!, Prs]
          have Pg' : ∀ p q, p < k + 1 → p < q → q < c.coeffs.size →
              ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
                (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[p]! ≠ 0 →
              ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
                (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[q]! ≠ 0 →
              c.lits[q]! ≠ c.lits[p]! ^^^ 1 := by
            intro p q hp hpq hq hvp hvq
            have hle' : ∀ x, ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
                (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[x]! ≤ V[x]! := fun x =>
              cs2_le V k j _ _ x (by rw [hVk]; omega) (by rw [hVj]; omega)
            by_cases hpk : p = k
            · subst hpk
              intro e
              rw [hV', ite_eq_right (by omega), ite_eq_left rfl] at hvp
              by_cases hqs : q < c.split
              · exact hlater q (by omega) hqs e
              · have := hjuniq q (by omega) hq e
                subst this
                rw [hV', ite_eq_left rfl] at hvq
                omega
            · exact Pg p q (by omega) hpq hq (fun h => hvp (by have := hle' p; omega))
                (fun h => hvq (by have := hle' q; omega))
          have hmk : mcoef c look k = 0 := by unfold mcoef; rw [hidxl]; simp
          have hV'k : ((V.set! k (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!)).set! j
              (c.coeffs[j]! - min c.coeffs[k]! c.coeffs[j]!))[k]! =
              c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]! := by
            rw [hV', ite_eq_right (by omega), ite_eq_left rfl]
          split
          · rename_i hpos
            obtain ⟨e1, e2⟩ := decA_push2 outC outL
              (c.coeffs[k]! - min c.coeffs[k]! c.coeffs[j]!) c.lits[k]! Po1
            refine ⟨rfl, _, by simp [hVs], Pa', Pb', Pd1', Pd2', Prs',
              hR.trans Pf, Pg', e1, ?_⟩
            rw [e2, Po2, out_step V _ c.lits k (mcoef c look) hVlt, hV'k, ite_eq_left (by omega), hmk]
            simp
          · rename_i hpos
            refine ⟨rfl, _, by simp [hVs], Pa', Pb', Pd1', Pd2', Prs',
              hR.trans Pf, Pg', Po1, ?_⟩
            rw [Po2, out_step V _ c.lits k (mcoef c look) hVlt, hV'k, ite_eq_right (by omega)]

            simp
      · -- no complement of literal k in the second block
        rename_i hB
        have hB' : look (c.lits[k]! ^^^ 1) = c.coeffs.size := by simpa using hB
        have hnoc : ∀ q, c.split ≤ q → q < c.coeffs.size → c.lits[q]! ≠ c.lits[k]! ^^^ 1 := by
          rcases (hI k hk).2 with ⟨-, h⟩ | ⟨-, h2', -⟩
          · exact h
          · omega
        have Pg' : ∀ p q, p < k + 1 → p < q → q < c.coeffs.size → V[p]! ≠ 0 → V[q]! ≠ 0 →
            c.lits[q]! ≠ c.lits[p]! ^^^ 1 := by
          intro p q hp hpq hq hvp hvq
          by_cases hpk : p = k
          · subst hpk
            by_cases hqs : q < c.split
            · exact hlater q hpq hqs
            · exact hnoc q (by omega) hq
          · exact Pg p q (by omega) hpq hq hvp hvq
        have Pa' : ∀ p, k + 1 ≤ p → p < c.split → V[p]! = c.coeffs[p]! :=
          fun p hp1 hp2 => Pa p (by omega) hp2
        have Pb' : ∀ p, c.split ≤ p → p < c.coeffs.size →
            (∀ p', p' < k + 1 → c.lits[p']! ≠ c.lits[p]! ^^^ 1) → V[p]! = c.coeffs[p]! :=
          fun p hp1 hp2 hpre => Pb p hp1 hp2 (fun p' hp' => hpre p' (by omega))
        split
        · rename_i hpos
          split
          · -- merge with the second-block term of the same literal
            rename_i hMg
            have hMg' : look (c.lits[k]!) ≠ c.coeffs.size := by simpa using hMg
            obtain ⟨hj1, hj2, hj3⟩ : c.split ≤ look (c.lits[k]!) ∧
                look (c.lits[k]!) < c.coeffs.size ∧ c.lits[look (c.lits[k]!)]! = c.lits[k]! := by
              rcases (hI k hk).1 with ⟨h, -⟩ | h
              · exact absurd h hMg'
              · exact h
            have hjuniq : ∀ q, c.split ≤ q → q < c.coeffs.size → c.lits[q]! = c.lits[k]! →
                q = look (c.lits[k]!) := fun q h1 h2 h3 => (look_unique (hI k hk).1 hb2 h1 h2 h3).symm
            have hmk : mcoef c look k = c.coeffs[look (c.lits[k]!)]! := by
              unfold mcoef; rw [ite_eq_left hMg']
            generalize hJ : look (c.lits[k]!) = j at hj1 hj2 hj3 hjuniq hmk ⊢
            have hVj : V[j]! = c.coeffs[j]! :=
              Pb j hj1 hj2 (fun p' hp' => by rw [hj3]; exact (hprev p' hp').2)
            have hremj : rem[j - c.split]! = c.coeffs[j]! := by
              rw [Pd1 j hj1 hj2 (fun p' hp' e => absurd (e.trans hj3) (hprev p' hp').1), hVj]
            right; refine ⟨_, rfl, ?_⟩
            obtain ⟨e1, e2⟩ := decA_push2 outC outL (c.coeffs[k]! + rem[j - c.split]!)
              c.lits[k]! Po1
            have hrem' : ∀ p, c.split ≤ p → p < c.coeffs.size →
                (rem.set! (j - c.split) 0)[p - c.split]! =
                if p = j then 0 else rem[p - c.split]! := by
              intro p hp1 hp2
              rw [natArr_getElem!_set!]
              by_cases hpj : p = j
              · subst hpj; simp [Prs]; omega
              · rw [ite_eq_right (by omega), ite_eq_right hpj]
            refine ⟨rfl, V, hVs, Pa', Pb', ?_, ?_, by rw [natArr_size_set!, Prs], Pf, Pg', e1, ?_⟩
            · intro p hp1 hp2 hpre
              rw [hrem' p hp1 hp2]
              by_cases hpj : p = j
              · subst hpj
                exact absurd (hpre k (by omega) hj3.symm) (by rw [hVk]; exact hak)
              · rw [ite_eq_right hpj]
                exact Pd1 p hp1 hp2 (fun p' hp' e => hpre p' (by omega) e)
            · intro p hp1 hp2 p' hp' e hv
              rw [hrem' p hp1 hp2]
              by_cases hpj : p = j
              · rw [ite_eq_left hpj]
              · rw [ite_eq_right hpj]
                by_cases hpk : p' = k
                · subst hpk; exact absurd (hjuniq p hp1 hp2 e.symm) hpj
                · exact Pd2 p hp1 hp2 p' (by omega) e hv
            · rw [e2, Po2, out_step V V c.lits k (mcoef c look) (fun _ _ => rfl), hVk,
                ite_eq_left hak, hmk, hremj]
          · -- no second-block term with the same literal
            rename_i hMg
            have hMg' : look (c.lits[k]!) = c.coeffs.size := by simpa using hMg
            have hnolk : ∀ q, c.split ≤ q → q < c.coeffs.size → c.lits[q]! ≠ c.lits[k]! := by
              rcases (hI k hk).1 with ⟨-, h⟩ | ⟨-, h2', -⟩
              · exact h
              · omega
            have hmk : mcoef c look k = 0 := by unfold mcoef; rw [hMg']; simp
            right; refine ⟨_, rfl, ?_⟩
            obtain ⟨e1, e2⟩ := decA_push2 outC outL c.coeffs[k]! c.lits[k]! Po1
            refine ⟨rfl, V, hVs, Pa', Pb', ?_, ?_, Prs, Pf, Pg', e1, ?_⟩
            · intro p hp1 hp2 hpre
              exact Pd1 p hp1 hp2 (fun p' hp' e => hpre p' (by omega) e)
            · intro p hp1 hp2 p' hp' e hv
              by_cases hpk : p' = k
              · subst hpk; exact absurd e.symm (hnolk p hp1 hp2)
              · exact Pd2 p hp1 hp2 p' (by omega) e hv
            · rw [e2, Po2, out_step V V c.lits k (mcoef c look) (fun _ _ => rfl), hVk,
                ite_eq_left hak, hmk]
              simp
        · rename_i hneg
          exact absurd (Nat.pos_of_ne_zero hak) hneg
  dsimp only at hgen
  rcases H with hd | hP
  · have hd' : (Id.run r).fst = some (normalizeGeneralF c) := hd
    simp only [Id.run_bind, hd']
    exact hgen
  · obtain ⟨hnone, V, hVs, -, Pb, Pd1, Pd2, Prs, Pf, Pg, Po1, Po2⟩ := hP
    have hnone' : (Id.run r).fst = none := hnone
    simp only [Id.run_bind, hnone', Id.run_pure]
    unfold Id.run
    obtain ⟨-, f2⟩ := final_fold r.2.1 c.lits r.2.2.2.1 r.2.2.2.2 c.split c.coeffs.size
      (by omega) Po1
    rw [fromFConstr_dec]
    dsimp only
    rw [← Pf, R_filter']
    have hII : ∀ p q, p < q → q < c.coeffs.size → V[p]! ≠ 0 → V[q]! ≠ 0 →
        c.lits[q]! ≠ c.lits[p]! ^^^ 1 := by
      intro p q hpq hq hp0 hq0
      by_cases hps : p < c.split
      · exact Pg p q hps hpq hq hp0 hq0
      · exact (blk_ne hb2 (by omega) (by omega) (by omega) hq (by omega)).2
    rw [R_merge_all _ _ _ rfl (filter_live_all _) (noComp_of_II V c.lits c.coeffs.size hVs hII)]
    have hdec : (decA V c.lits).filter lv =
        ((List.range c.split).filter (fun p => V[p]! != 0)).map
          (fun p => (V[p]!, litOfCode c.lits[p]!)) ++
        ((List.range' c.split (c.coeffs.size - c.split)).filter (fun p => V[p]! != 0)).map
          (fun p => (V[p]!, litOfCode c.lits[p]!)) := by
      unfold decA
      rw [hVs, List.range_eq_range', List.range_eq_range',
        show c.coeffs.size = c.split + (c.coeffs.size - c.split) by omega,
        ← List.range'_append_1, List.map_append, List.filter_append, List.filter_map,
        List.filter_map]
      simp only [Nat.zero_add, Nat.add_sub_cancel_left]
      rfl
    have hnodup1 : ((((List.range c.split).filter (fun p => V[p]! != 0)).map
          (fun p => (V[p]!, litOfCode c.lits[p]!))).map (·.2)).Nodup := by
      rw [List.map_map]
      apply nodup_map_of_inj _ _ (List.nodup_range.filter _)
      intro x hx y hy e
      simp only [List.mem_filter, List.mem_range] at hx hy
      simp only [Function.comp] at e
      apply Classical.byContradiction; intro hxy
      exact (blk_ne hb1 (Nat.zero_le _) hx.1 (Nat.zero_le _) hy.1 hxy).1 (litOfCode_inj e).symm
    have hnodup2 : ((((List.range' c.split (c.coeffs.size - c.split)).filter
          (fun p => V[p]! != 0)).map (fun p => (V[p]!, litOfCode c.lits[p]!))).map (·.2)).Nodup := by
      rw [List.map_map]
      apply nodup_map_of_inj _ _ (List.Pairwise.filter _ (List.nodup_range' (s := c.split) (n := c.coeffs.size - c.split)))
      intro x hx y hy e
      simp only [List.mem_filter, List.mem_range'] at hx hy
      simp only [Function.comp] at e
      apply Classical.byContradiction; intro hxy
      exact (blk_ne hb2 (by omega) (by omega) (by omega) (by omega) hxy).1 (litOfCode_inj e).symm
    rw [hdec, merge_two _ _ hnodup1 hnodup2]
    simp only [Sat.PB.Constr.mk.injEq, and_true]
    rw [f2, Po2]
    congr 1
    · rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      simp only [List.mem_filter, List.mem_range] at hp
      simp only [Function.comp]
      rw [sumOf_eq_mcoef c look V hI hb1 hb2 (by omega) Pb p hp.1]
    · rw [List.filter_map, List.filter_filter]
      have hE : ∀ x, c.split ≤ x → x < c.coeffs.size →
          (((((List.range c.split).filter (fun p => V[p]! != 0)).map
            (fun p => (V[p]!, litOfCode c.lits[p]!))).map (·.2)).contains
              (litOfCode c.lits[x]!) = true ↔
          ∃ p, p < c.split ∧ V[p]! ≠ 0 ∧ c.lits[p]! = c.lits[x]!) := by
        intro x _ _
        simp only [List.contains_iff_mem, List.map_map, List.mem_map, List.mem_filter,
          List.mem_range, Function.comp, bne_iff_ne, ne_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, e⟩
          exact ⟨p, hp1, hp2, litOfCode_inj e⟩
        · rintro ⟨p, hp1, hp2, e⟩
          exact ⟨p, ⟨hp1, hp2⟩, by rw [e]⟩
      apply map_filter_congr
      · intro x hx
        simp only [List.mem_range'_1] at hx
        have hx1 : c.split ≤ x := by omega
        have hx2 : x < c.coeffs.size := by omega
        simp only [Function.comp]
        by_cases hEx : ∃ p, p < c.split ∧ V[p]! ≠ 0 ∧ c.lits[p]! = c.lits[x]!
        · obtain ⟨p, hp1, hp2, hp3⟩ := hEx
          have h0 := Pd2 x hx1 hx2 p hp1 hp3 hp2
          have hc := (hE x hx1 hx2).2 ⟨p, hp1, hp2, hp3⟩
          simp only [h0, hc]; simp
        · have hrem := Pd1 x hx1 hx2 (fun p' hp' e => by
            apply Classical.byContradiction; intro hne
            exact hEx ⟨p', hp', hne, e⟩)
          have hc : ((((List.range c.split).filter (fun p => V[p]! != 0)).map
              (fun p => (V[p]!, litOfCode c.lits[p]!))).map (·.2)).contains
                (litOfCode c.lits[x]!) = false := by
            cases h : ((((List.range c.split).filter (fun p => V[p]! != 0)).map
              (fun p => (V[p]!, litOfCode c.lits[p]!))).map (·.2)).contains
                (litOfCode c.lits[x]!)
            · rfl
            · exact absurd ((hE x hx1 hx2).1 h) hEx
          simp only [hc, hrem]
          rw [Bool.not_false, Bool.true_and]; cases V[x]! <;> simp
      · intro x hx hP1
        simp only [List.mem_range'_1] at hx
        have hx1 : c.split ≤ x := by omega
        have hx2 : x < c.coeffs.size := by omega
        simp only [decide_eq_true_eq] at hP1
        have hEx : ¬ ∃ p, p < c.split ∧ V[p]! ≠ 0 ∧ c.lits[p]! = c.lits[x]! := by
          rintro ⟨p, hp1, hp2, hp3⟩
          have := Pd2 x hx1 hx2 p hp1 hp3 hp2
          omega
        have hrem := Pd1 x hx1 hx2 (fun p' hp' e => by
          apply Classical.byContradiction; intro hne
          exact hEx ⟨p', hp', hne, e⟩)
        rw [hrem]

theorem twoBlocksWith_eq (sp : Unit → FConstr) (c : FConstr) (hwf : FWF c) (_h0 : 0 < c.split)
    (h1 : c.split < c.coeffs.size) (hb1 : BlockOn c 0 c.split)
    (hb2 : BlockOn c c.split c.coeffs.size)
    (hsp : fromFConstr (sp ()) = normalizeConstr (fromFConstr c)) :
    fromFConstr (normalizeTwoBlocksWith sp c) = normalizeConstr (fromFConstr c) := by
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
    exact twoBlocksLook_eq _ c hwf _h0 h1 hb1 hb2
      (idx_lookSpec c (M + 2) idx hI (fun k hk => by have := hMb k (by omega); omega))

theorem twoBlocksDense_eq (c : FConstr) (hwf : FWF c) (h0 : 0 < c.split)
    (h1 : c.split < c.coeffs.size) (hb1 : BlockOn c 0 c.split)
    (hb2 : BlockOn c c.split c.coeffs.size) :
    fromFConstr (normalizeTwoBlocksDense c) = normalizeConstr (fromFConstr c) :=
  twoBlocksWith_eq _ c hwf h0 h1 hb1 hb2 (normalizeGeneralF_eq c hwf)

end PBCatcher.Reflect.Fast
