/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.FromVeriPB

/-!
# The array normalizer equals the verified normalizer

`normalizeConstrFast` (the runtime implementation of `normalizeConstr`)
computes exactly `normalizeConstr`: `normalizeConstrFast_eq`. The function
equality `normalizeConstr_eq_fast` derived from it is a `@[csimp]` rule: in
every definition compiled after it (in this module's importers: the
checker modules `ReflectCheck`, `ReflectFast`, `Reflect` and everything
above them) the compiler replaces `normalizeConstr` by
`normalizeConstrFast`. Lean accepts a `@[csimp]` rule for any constant of
type `@f = @g`; this one is a theorem, which the kernel checks (the audit
requires every rule to be a theorem in its strict list), so this replacement
is proved, unlike an `@[implemented_by]` attribute. This module is therefore owned by the
precompiled library `PBCatcherReflect` (see `lakefile.toml`).

Structure of the proof:
1. The verified loop `normalizeConstr.go` is independent of its fuel above the
   potential `2 · length + [no zero]`; `R t d` is the loop run to its fixpoint,
   and each kind of step (drop a zero, cancel a pair, merge a pair) preserves `R`.
2. `normGeneralLoop` simulates the verified loop step by step on the decoded
   arrays.
3. Phase A of `normalizeArraysCore` drops zeros (`R` ignores zeros); phase B,
   while unblocked, keeps `R` and ends without live complementary pairs;
   phase C then computes the merge of like terms into their first occurrence,
   which is what the verified loop does from there.
4. `R` commutes with a renaming of the variables that is injective on the
   variables that occur (`R_ren`), so running phases B and C on densely
   renamed literal codes (`denseRename`) and mapping the output back gives
   the same result (`normalizeArraysCore_eq`, renaming branch).
-/

namespace PBCatcher.NormRefine

open PBCatcher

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

open Sat.PB (Term)

/-! ### Basic list lemmas -/

theorem normIte_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

theorem normFoldl_range'_inv {β : Type} (P : Nat → β → Prop) (f : β → Nat → β) (s m : Nat)
    (b : β) (h0 : P s b) (h : ∀ k b, s ≤ k → k < s + m → P k b → P (k + 1) (f b k)) :
    P (s + m) ((List.range' s m).foldl f b) := by
  induction m generalizing s b with
  | zero => simpa using h0
  | succ m ih =>
    rw [List.range'_succ, List.foldl_cons]
    have := ih (s + 1) (f b s) (h s b (Nat.le_refl _) (by omega) h0)
      (fun k b h1 h2 hk => h k b (by omega) (by omega) hk)
    rwa [show s + 1 + m = s + (m + 1) by omega] at this

theorem set_two {α : Type} (A B C : List α) (a b x y : α) :
    ((A ++ a :: B ++ b :: C).set A.length x).set (A.length + 1 + B.length) y =
      A ++ x :: B ++ y :: C := by
  induction A with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.length_nil, List.set_cons_zero,
      Nat.zero_add]
    rw [Nat.add_comm, List.set_cons_succ]
    congr 1
    induction B with
    | nil => simp
    | cons h B ih => simp [ih]
  | cons h A ih =>
    simp only [List.cons_append, List.length_cons, List.set_cons_succ]
    rw [show A.length + 1 + 1 + B.length = (A.length + 1 + B.length) + 1 by omega,
      List.set_cons_succ, ih]

theorem set_erase_two {α : Type} (A B C : List α) (a b x : α) :
    ((A ++ a :: B ++ b :: C).set A.length x).eraseIdx (A.length + 1 + B.length) =
      A ++ x :: B ++ C := by
  induction A with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.length_nil, List.set_cons_zero,
      Nat.zero_add]
    rw [Nat.add_comm, List.eraseIdx_cons_succ]
    congr 1
    induction B with
    | nil => simp
    | cons h B ih => simp [ih]
  | cons h A ih =>
    simp only [List.cons_append, List.length_cons, List.set_cons_succ]
    rw [show A.length + 1 + 1 + B.length = (A.length + 1 + B.length) + 1 by omega,
      List.eraseIdx_cons_succ, ih]

-- duplicate of a private lemma in Reflect.lean (Reflect.lean is precompiled and cannot import this module)
private theorem list_two_point_decomp {α : Type} (l : List α)
    (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (hij : i < j) :
    l = l.take i ++ l[i] ::
      (l.drop (i + 1)).take (j - i - 1) ++
        l[j] :: l.drop (j + 1) := by
  have hlen : j - i - 1 < (l.drop (i + 1)).length := by
    simp [List.length_drop]; omega
  have eq_inner_drop : (l.drop (i + 1)).drop (j - i - 1) =
      l[j] :: l.drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
    congr 1
    · simp [List.getElem_drop]; congr 1; omega
    · rw [List.drop_drop]; congr 1; omega
  have eq_inner : l.drop (i + 1) =
      (l.drop (i + 1)).take (j - i - 1) ++
        l[j] :: l.drop (j + 1) := by
    have h := (List.take_append_drop (j - i - 1)
      (l.drop (i + 1))).symm
    rw [eq_inner_drop] at h; exact h
  have eq_outer := (List.take_append_drop i l).symm
  rw [List.drop_eq_getElem_cons hi] at eq_outer
  rw [eq_inner] at eq_outer
  have reassoc : ∀ (a : α) (xs ys zs : List α),
      xs ++ a :: (ys ++ zs) = (xs ++ a :: ys) ++ zs := by
    intros; simp [List.append_assoc, List.cons_append]
  rw [reassoc] at eq_outer
  exact eq_outer

theorem take_set_drop_set {α : Type} (t : List α) (i j : Nat) (x y : α)
    (hij : i < j) (hj : j < t.length) :
    t.take i ++ x :: (t.drop (i + 1)).take (j - i - 1) ++ y :: t.drop (j + 1) =
      (t.set i x).set j y := by
  have hd := list_two_point_decomp t i j (by omega) hj hij
  have h1 : (t.take i).length = i := by simp; omega
  have h2 : ((t.drop (i + 1)).take (j - i - 1)).length = j - i - 1 := by simp; omega
  conv => rhs; rw [hd]
  have := set_two (t.take i) ((t.drop (i + 1)).take (j - i - 1)) (t.drop (j + 1)) t[i] t[j] x y
  rw [h1, h2, show i + 1 + (j - i - 1) = j by omega] at this
  rw [this]

theorem take_set_drop_erase {α : Type} (t : List α) (i j : Nat) (x : α)
    (hij : i < j) (hj : j < t.length) :
    t.take i ++ x :: (t.drop (i + 1)).take (j - i - 1) ++ t.drop (j + 1) =
      (t.set i x).eraseIdx j := by
  have hd := list_two_point_decomp t i j (by omega) hj hij
  have h1 : (t.take i).length = i := by simp; omega
  have h2 : ((t.drop (i + 1)).take (j - i - 1)).length = j - i - 1 := by simp; omega
  conv => rhs; rw [hd]
  have := set_erase_two (t.take i) ((t.drop (i + 1)).take (j - i - 1)) (t.drop (j + 1))
    t[i] t[j] x
  rw [h1, h2, show i + 1 + (j - i - 1) = j by omega] at this
  rw [this]

/-! ### Guards of the verified search functions (duplicates of Reflect.lean) -/

theorem findIdx?_lt {α : Type} (l : List α) (p : α → Bool) (k : Nat)
    (h : l.findIdx? p = some k) : k < l.length :=
  (List.findIdx?_eq_some_iff_getElem.mp h).1

-- duplicate of a private lemma in Reflect.lean (Reflect.lean is precompiled and cannot import this module)
private theorem findLikeTermIdx_go_some (terms : List Term) :
    ∀ (ts : List Term) (i p q : Nat), ts = terms.drop i →
      PBCatcher.findLikeTermIdx.go i ts = some (p, q) →
      ∃ (hp : p < terms.length) (hq : q < terms.length),
        p < q ∧ (terms[q].2 == terms[p].2) = true
  | [], _, _, _, _, h => by simp [PBCatcher.findLikeTermIdx.go] at h
  | (a, l) :: rest, i, p, q, hts, h => by
    have hi : i < terms.length := by
      have := congrArg List.length hts
      simp only [List.length_cons, List.length_drop] at this; omega
    have hti : terms[i] = (a, l) := by
      have := congrArg (·[0]?) hts
      simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem hi, Option.some.injEq] at this
      exact this.symm
    have hrest : rest = terms.drop (i + 1) := by
      have := congrArg List.tail hts; simpa using this
    simp only [PBCatcher.findLikeTermIdx.go] at h
    cases hf : rest.findIdx? (fun (_, l') => l' == l) with
    | none => rw [hf] at h; exact findLikeTermIdx_go_some terms rest (i + 1) p q hrest h
    | some off =>
      rw [hf] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hoff, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hq : i + 1 + off < terms.length := by
        have := congrArg List.length hrest; simp only [List.length_drop] at this; omega
      have htq : terms[i + 1 + off] = rest[off] := by
        simp only [hrest, List.getElem_drop]
      refine ⟨hi, hq, by omega, ?_⟩
      rw [htq, hti]; exact hp

-- duplicate of a private lemma in Reflect.lean (Reflect.lean is precompiled and cannot import this module)
private theorem findValidCompPairIdx_go_some (terms : List Term) (degree : Nat) :
    ∀ (ts : List Term) (i p q : Nat), ts = terms.drop i →
      PBCatcher.findValidCompPairIdx.go terms degree i ts = some (p, q) →
      ∃ (hp : p < terms.length) (hq : q < terms.length),
        p < q ∧ (terms[q].2 == terms[p].2.negate) = true ∧
        min terms[p].1 terms[q].1 ≤ degree
  | [], _, _, _, _, h => by simp [PBCatcher.findValidCompPairIdx.go] at h
  | (a, l) :: rest, i, p, q, hts, h => by
    have hi : i < terms.length := by
      have := congrArg List.length hts
      simp only [List.length_cons, List.length_drop] at this; omega
    have hti : terms[i] = (a, l) := by
      have := congrArg (·[0]?) hts
      simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem hi, Option.some.injEq] at this
      exact this.symm
    have hrest : rest = terms.drop (i + 1) := by
      have := congrArg List.tail hts; simpa using this
    simp only [PBCatcher.findValidCompPairIdx.go] at h
    cases hf : rest.findIdx? (fun (_, l') => l' == l.negate) with
    | none =>
      rw [hf] at h; exact findValidCompPairIdx_go_some terms degree rest (i + 1) p q hrest h
    | some off =>
      rw [hf] at h
      obtain ⟨hoff, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hq : i + 1 + off < terms.length := by
        have := congrArg List.length hrest; simp only [List.length_drop] at this; omega
      have htq : terms[i + 1 + off] = rest[off] := by
        simp only [hrest, List.getElem_drop]
      have hbang : terms[i + 1 + off]! = terms[i + 1 + off] := getElem!_pos terms _ hq
      simp only [hbang] at h
      split at h
      · next hle =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hi, hq, by omega, ?_, ?_⟩
        · rw [htq, hti]; exact hp
        · rw [hti]; exact hle
      · exact findValidCompPairIdx_go_some terms degree rest (i + 1) p q hrest h

private theorem findLikeTermIdx_some (terms : List Term) (p q : Nat)
    (h : PBCatcher.findLikeTermIdx terms = some (p, q)) :
    ∃ (hp : p < terms.length) (hq : q < terms.length),
      p < q ∧ (terms[q].2 == terms[p].2) = true :=
  findLikeTermIdx_go_some terms terms 0 p q (by simp) h

private theorem findValidCompPairIdx_some (terms : List Term) (degree p q : Nat)
    (h : PBCatcher.findValidCompPairIdx terms degree = some (p, q)) :
    ∃ (hp : p < terms.length) (hq : q < terms.length),
      p < q ∧ (terms[q].2 == terms[p].2.negate) = true ∧
      min terms[p].1 terms[q].1 ≤ degree :=
  findValidCompPairIdx_go_some terms degree terms 0 p q (by simp) h

theorem findZeroIdx_none_iff (ts : List Term) :
    PBCatcher.findZeroIdx ts = none ↔ ∀ t ∈ ts, t.1 ≠ 0 := by
  unfold PBCatcher.findZeroIdx
  rw [List.findIdx?_eq_none_iff]
  simp

/-! ### Fuel independence of the verified loop -/

/-- Potential of the verified loop: every step lowers it by at least one. -/
def pot (t : List Term) : Nat := 2 * t.length + (if PBCatcher.findZeroIdx t = none then 1 else 0)

theorem pot_pos (t : List Term) : 1 ≤ pot t := by
  unfold pot
  cases t with
  | nil => simp [PBCatcher.findZeroIdx]
  | cons x xs => simp only [List.length_cons]; split <;> omega

theorem pot_zero_step (t : List Term) (idx : Nat) (h : PBCatcher.findZeroIdx t = some idx) :
    pot (t.take idx ++ t.drop (idx + 1)) + 1 ≤ pot t := by
  have hidx : idx < t.length := findIdx?_lt _ _ _ h
  unfold pot
  rw [h]
  have hlen : (t.take idx ++ t.drop (idx + 1)).length = t.length - 1 := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  rw [hlen]; split <;> simp <;> omega

theorem pot_cancel_step (t : List Term) (i j : Nat) (hi : i < t.length) (hj : j < t.length)
    (hij : i < j) (hz : PBCatcher.findZeroIdx t = none) (x y : Term)
    (hxy : x.1 = 0 ∨ y.1 = 0) :
    pot (t.take i ++ x :: (t.drop (i + 1)).take (j - i - 1) ++ y :: t.drop (j + 1)) + 1 ≤
      pot t := by
  rw [take_set_drop_set t i j x y hij hj]
  unfold pot
  rw [hz]
  have hz' : PBCatcher.findZeroIdx ((t.set i x).set j y) ≠ none := by
    intro hn
    have := (findZeroIdx_none_iff _).mp hn
    rcases hxy with hx | hx
    · exact this x (by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp; omega, ?_⟩
        simp only [List.getElem_set]
        split
        · omega
        · simp) hx
    · exact this y (by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp; omega, by simp⟩) hx
  rw [ite_eq_right hz']
  simp

theorem pot_merge_step (t : List Term) (i j : Nat) (_hi : i < t.length) (hj : j < t.length)
    (hij : i < j) (x : Term) :
    pot (t.take i ++ x :: (t.drop (i + 1)).take (j - i - 1) ++ t.drop (j + 1)) + 1 ≤ pot t := by
  rw [take_set_drop_erase t i j x hij hj]
  unfold pot
  simp only [List.length_eraseIdx, List.length_set, hj, ite_true]
  split <;> split <;> omega

/-- The verified loop does not depend on its fuel above the potential. -/
theorem go_indep : ∀ (f f' : Nat) (t : List Term) (d : Nat), pot t ≤ f → pot t ≤ f' →
    normalizeConstr.go f t d = normalizeConstr.go f' t d
  | 0, _, t, _, h, _ => absurd h (by have := pot_pos t; omega)
  | _ + 1, 0, t, _, _, h => absurd h (by have := pot_pos t; omega)
  | n + 1, n' + 1, t, d, h, h' => by
    simp only [normalizeConstr.go]
    cases hzero : PBCatcher.findZeroIdx t with
    | some idx =>
      have := pot_zero_step t idx hzero
      exact go_indep n n' _ d (by omega) (by omega)
    | none =>
      cases hpair : PBCatcher.findValidCompPairIdx t d with
      | some pair =>
        obtain ⟨i, j⟩ := pair
        obtain ⟨hi, hj, hij, hlit, hle⟩ := findValidCompPairIdx_some t d i j hpair
        simp only [dite_eq_left hi, dite_eq_left hj, dite_eq_left hij, dite_eq_left hlit, dite_eq_left hle]
        have := pot_cancel_step t i j hi hj hij hzero
          (t[i].1 - min t[i].1 t[j].1, t[i].2) (t[j].1 - min t[i].1 t[j].1, t[i].2.negate)
          (by simp only; omega)
        exact go_indep n n' _ _ (by omega) (by omega)
      | none =>
        cases hlike : PBCatcher.findLikeTermIdx t with
        | some pair =>
          obtain ⟨i, j⟩ := pair
          obtain ⟨hi, hj, hij, hlit⟩ := findLikeTermIdx_some t i j hlike
          simp only [dite_eq_left hi, dite_eq_left hj, dite_eq_left hij, dite_eq_left hlit]
          have := pot_merge_step t i j hi hj hij (t[i].1 + t[j].1, t[i].2)
          exact go_indep n n' _ _ (by omega) (by omega)
        | none => rfl

/-- The verified loop run to its fixpoint. -/
def R (t : List Term) (d : Nat) : Sat.PB.Constr := normalizeConstr.go (2 * t.length + 1) t d

theorem pot_le (t : List Term) : pot t ≤ 2 * t.length + 1 := by
  unfold pot; split <;> omega

theorem go_eq_R (f : Nat) (t : List Term) (d : Nat) (h : pot t ≤ f) :
    normalizeConstr.go f t d = R t d :=
  go_indep f _ t d h (pot_le t)

theorem normalizeConstr_eq_R (c : Sat.PB.Constr) :
    normalizeConstr c = R c.terms c.degree := by
  unfold normalizeConstr
  apply go_eq_R
  have := pot_le c.terms
  simp only [normFuel]; omega

/-! ### Steps of the verified loop preserve `R` -/

theorem R_zero_step (t : List Term) (d idx : Nat) (h : PBCatcher.findZeroIdx t = some idx) :
    R t d = R (t.eraseIdx idx) d := by
  have hp := pot_zero_step t idx h
  have hle := pot_le t
  rw [R, normalizeConstr.go.eq_2]
  simp only [h]
  rw [go_eq_R _ _ _ (by omega), List.eraseIdx_eq_take_drop_succ]

theorem R_cancel_step (t : List Term) (d i j : Nat) (hz : PBCatcher.findZeroIdx t = none)
    (h : PBCatcher.findValidCompPairIdx t d = some (i, j)) :
    ∃ (hi : i < t.length) (hj : j < t.length), i < j ∧ t[j].2 = t[i].2.negate ∧
      min t[i].1 t[j].1 ≤ d ∧
      R t d = R ((t.set i (t[i].1 - min t[i].1 t[j].1, t[i].2)).set j
        (t[j].1 - min t[i].1 t[j].1, t[j].2)) (d - min t[i].1 t[j].1) := by
  obtain ⟨hi, hj, hij, hlit, hle⟩ := findValidCompPairIdx_some t d i j h
  refine ⟨hi, hj, hij, eq_of_beq hlit, hle, ?_⟩
  have hp := pot_cancel_step t i j hi hj hij hz
    (t[i].1 - min t[i].1 t[j].1, t[i].2) (t[j].1 - min t[i].1 t[j].1, t[i].2.negate)
    (by simp only; omega)
  have hle' := pot_le t
  rw [R, normalizeConstr.go.eq_2]
  simp only [hz, h, dite_eq_left hi, dite_eq_left hj, dite_eq_left hij, dite_eq_left hlit, dite_eq_left hle]
  rw [go_eq_R _ _ _ (by omega), take_set_drop_set t i j _ _ hij hj, eq_of_beq hlit]

theorem R_merge_step (t : List Term) (d i j : Nat) (hz : PBCatcher.findZeroIdx t = none)
    (hc : PBCatcher.findValidCompPairIdx t d = none)
    (h : PBCatcher.findLikeTermIdx t = some (i, j)) :
    ∃ (hi : i < t.length) (hj : j < t.length), i < j ∧ t[j].2 = t[i].2 ∧
      R t d = R ((t.set i (t[i].1 + t[j].1, t[i].2)).eraseIdx j) d := by
  obtain ⟨hi, hj, hij, hlit⟩ := findLikeTermIdx_some t i j h
  refine ⟨hi, hj, hij, eq_of_beq hlit, ?_⟩
  have hp := pot_merge_step t i j hi hj hij (t[i].1 + t[j].1, t[i].2)
  have hle' := pot_le t
  rw [R, normalizeConstr.go.eq_2]
  simp only [hz, hc, h, dite_eq_left hi, dite_eq_left hj, dite_eq_left hij, dite_eq_left hlit]
  rw [go_eq_R _ _ _ (by omega), take_set_drop_erase t i j _ hij hj]

theorem R_fix (t : List Term) (d : Nat) (hz : PBCatcher.findZeroIdx t = none)
    (hc : PBCatcher.findValidCompPairIdx t d = none)
    (h : PBCatcher.findLikeTermIdx t = none) : R t d = ⟨t, d⟩ := by
  rw [R, normalizeConstr.go.eq_2]
  simp only [hz, hc, h]

/-! ### Literal codes and decoding of the arrays -/

theorem litOfCode_litCode (l : Sat.PB.Literal) : litOfCode (litCode l) = l := by
  cases l <;> simp [litOfCode, litCode] <;> omega

theorem litOfCode_inj {a b : Nat} (h : litOfCode a = litOfCode b) : a = b := by
  unfold litOfCode at h
  split at h <;> split at h <;> simp_all only [beq_iff_eq, Nat.mod_two_not_eq_zero, reduceCtorEq,
    Sat.PB.Literal.pos.injEq, Sat.PB.Literal.neg.injEq] <;> omega

theorem litOfCode_beq (a b : Nat) : (litOfCode a == litOfCode b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨litOfCode_inj, fun e => e ▸ rfl⟩

theorem litOfCode_xor (c : Nat) : litOfCode (c ^^^ 1) = (litOfCode c).negate := by
  have h1 : (c ^^^ 1) / 2 = c / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (c ^^^ 1) % 2 = 1 ↔ c % 2 = 0 := by
    rw [Nat.xor_mod_two_eq_one]; omega
  unfold litOfCode
  rw [h1]
  by_cases hc : c % 2 = 0
  · have : (c ^^^ 1) % 2 = 1 := h2.2 hc
    simp [hc, this, Sat.PB.Literal.negate]
  · have : (c ^^^ 1) % 2 = 0 := by omega
    simp [hc, this, Sat.PB.Literal.negate]

/-- The term list encoded by parallel arrays (the decoding of `normalizeConstrFast`). -/
def decA (cs ls : Array Nat) : List Term :=
  (List.range cs.size).map fun i => (cs[i]!, litOfCode ls[i]!)

@[simp] theorem decA_length (cs ls : Array Nat) : (decA cs ls).length = cs.size := by
  simp [decA]

@[simp] theorem decA_getElem (cs ls : Array Nat) (k : Nat) (h : k < (decA cs ls).length) :
    (decA cs ls)[k] = (cs[k]!, litOfCode ls[k]!) := by
  simp [decA]

theorem decA_set (cs ls : Array Nat) (i v : Nat) (hi : i < cs.size) :
    decA (cs.set! i v) ls = (decA cs ls).set i (v, litOfCode ls[i]!) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [decA_getElem, List.getElem_set, natArr_getElem!_set!]
    by_cases hk : i = k
    · subst hk; simp [hi]
    · simp [hk]

theorem natArr_getElem!_erase (a : Array Nat) (i k : Nat) :
    (a.eraseIdxIfInBounds i)[k]! = (a.toList.eraseIdx i)[k]?.getD 0 := by
  rw [natArr_getElem!_eq, ← Array.getElem?_toList, Array.toList_eraseIdxIfInBounds]

theorem natArr_getElem!_toList (a : Array Nat) (k : Nat) (h : k < a.toList.length) :
    a.toList[k] = a[k]! := by
  rw [Array.length_toList] at h; simp [h]

theorem natArr_size_erase (a : Array Nat) (k : Nat) (hk : k < a.size) :
    (a.eraseIdxIfInBounds k).size = a.size - 1 := by
  rw [← Array.length_toList, Array.toList_eraseIdxIfInBounds, List.length_eraseIdx]
  simp [hk]

theorem decA_erase (cs ls : Array Nat) (k : Nat) (hk : k < cs.size) (hs : cs.size = ls.size) :
    decA (cs.eraseIdxIfInBounds k) (ls.eraseIdxIfInBounds k) = (decA cs ls).eraseIdx k := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, hk, natArr_size_erase]
  · intro m h1 h2
    simp only [decA_getElem, List.getElem_eraseIdx, natArr_getElem!_erase]
    simp only [decA_length, natArr_size_erase _ _ hk] at h1
    rw [List.getElem?_eraseIdx, List.getElem?_eraseIdx]
    split
    · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
      simp only [Option.getD_some]
      rw [natArr_getElem!_toList, natArr_getElem!_toList]
    · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
      simp only [Option.getD_some]
      rw [natArr_getElem!_toList, natArr_getElem!_toList]

theorem findIdx?_congr {α β : Type} (p : α → Bool) (q : β → Bool) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (∀ k (h1 : k < l1.length) (h2 : k < l2.length), p l1[k] = q l2[k]) →
      l1.findIdx? p = l2.findIdx? q
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hl, h => by
    simp only [List.findIdx?_cons]
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [h0, findIdx?_congr p q xs ys (by simpa using hl)
      (fun k h1 h2 => h (k + 1) (by simpa using h1) (by simpa using h2))]

theorem findZero_eq (cs ls : Array Nat) :
    cs.findIdx? (· == 0) = PBCatcher.findZeroIdx (decA cs ls) := by
  unfold PBCatcher.findZeroIdx
  rcases cs with ⟨l⟩
  rw [List.findIdx?_toArray]
  apply findIdx?_congr
  · simp
  · intro k h1 h2
    simp [h1]

/-! ### The scans of `normalizeArraysGeneral` -/

theorem scan_spec (ls : Array Nat) (n x : Nat) (s : Nat) (hs : s ≤ n) :
    s ≤ normScanNe ls n x s ∧ normScanNe ls n x s ≤ n ∧
    (∀ k, s ≤ k → k < normScanNe ls n x s → ls[k]! ≠ x) ∧
    (normScanNe ls n x s < n → ls[normScanNe ls n x s]! = x) := by
  induction s using normScanNe.induct ls n x with
  | case1 j h ih =>
    rw [normScanNe, dite_eq_left h]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    refine ⟨by omega, h2, fun k hk1 hk2 => ?_, h4⟩
    by_cases hk : k = j
    · subst hk; exact h.2
    · exact h3 k (by omega) hk2
  | case2 j h =>
    rw [normScanNe, dite_eq_right h]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and,
      Decidable.not_not] at h
    refine ⟨Nat.le_refl _, hs, fun k hk1 hk2 => by omega, fun hj => h hj⟩

theorem scan_findIdx (cs ls : Array Nat) (hs : cs.size = ls.size) (x s : Nat)
    (hsn : s ≤ cs.size) :
    ((decA cs ls).drop s).findIdx? (fun t => t.2 == litOfCode x) =
      if normScanNe ls cs.size x s < cs.size then some (normScanNe ls cs.size x s - s)
      else none := by
  obtain ⟨h1, h2, h3, h4⟩ := scan_spec ls cs.size x s hsn
  split
  · rename_i hlt
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simp; omega, ?_, ?_⟩
    · simp only [List.getElem_drop, decA_getElem, litOfCode_beq]
      rw [show s + (normScanNe ls cs.size x s - s) = normScanNe ls cs.size x s by omega, h4 hlt]
      simp
    · intro j hj
      simp only [List.getElem_drop, decA_getElem, litOfCode_beq, beq_iff_eq]
      exact h3 (s + j) (by omega) (by omega)
  · rename_i hge
    rw [List.findIdx?_eq_none_iff]
    intro t ht
    rw [List.mem_iff_getElem] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    simp only [List.getElem_drop, decA_getElem, litOfCode_beq]
    simp at hj
    simpa using h3 (s + j) (by omega) (by omega)

theorem normFindCompPair_some (cs ls : Array Nat) (n deg i : Nat) (p : Nat × Nat) :
    normFindCompPair cs ls n deg i (some p) = some p := by
  rw [normFindCompPair]; simp

theorem normFindLikePair_some (ls : Array Nat) (n i : Nat) (p : Nat × Nat) :
    normFindLikePair ls n i (some p) = some p := by
  rw [normFindLikePair]; simp

theorem pred_snd_eq (L : Sat.PB.Literal) :
    (fun x : Term => match x with | (_, l') => l' == L) = (fun t => t.2 == L) := by
  funext x; rfl

theorem findCompPair_eq (cs ls : Array Nat) (hs : cs.size = ls.size) (deg : Nat) :
    ∀ k i, cs.size - i = k → i ≤ cs.size →
      normFindCompPair cs ls cs.size deg i none =
        PBCatcher.findValidCompPairIdx.go (decA cs ls) deg i ((decA cs ls).drop i) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have : i = cs.size := by omega
    subst this
    rw [normFindCompPair, dite_eq_right (by simp)]
    rw [List.drop_eq_nil_of_le (by simp)]
    rfl
  | succ k ih =>
    intro i hk hi
    have hi' : i < cs.size := by omega
    rw [normFindCompPair, dite_eq_left (by simp [hi'])]
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp only [decA_getElem]
    rw [PBCatcher.findValidCompPairIdx.go, pred_snd_eq, ← litOfCode_xor,
      scan_findIdx cs ls hs _ (i + 1) (by omega)]
    obtain ⟨h1, h2, -, -⟩ := scan_spec ls cs.size (ls[i]! ^^^ 1) (i + 1) (by omega)
    split
    · rename_i hlt
      simp only
      rw [show i + 1 + (normScanNe ls cs.size (ls[i]! ^^^ 1) (i + 1) - (i + 1)) =
        normScanNe ls cs.size (ls[i]! ^^^ 1) (i + 1) by omega]
      have hbang : (decA cs ls)[normScanNe ls cs.size (ls[i]! ^^^ 1) (i + 1)]! =
          (cs[normScanNe ls cs.size (ls[i]! ^^^ 1) (i + 1)]!,
            litOfCode ls[normScanNe ls cs.size (ls[i]! ^^^ 1) (i + 1)]!) := by
        have hq : normScanNe ls cs.size (ls[i]! ^^^ 1) (i + 1) < (decA cs ls).length := by
          simp; omega
        rw [getElem!_pos (decA cs ls) (normScanNe ls cs.size (ls[i]! ^^^ 1) (i + 1)) hq,
          decA_getElem]
      simp only [hbang]
      split
      · rw [normFindCompPair_some]
      · exact ih (i + 1) (by omega) (by omega)
    · rename_i hge
      simp only
      exact ih (i + 1) (by omega) (by omega)

theorem findLikePair_eq (cs ls : Array Nat) (hs : cs.size = ls.size) :
    ∀ k i, cs.size - i = k → i ≤ cs.size →
      normFindLikePair ls cs.size i none =
        PBCatcher.findLikeTermIdx.go i ((decA cs ls).drop i) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have : i = cs.size := by omega
    subst this
    rw [normFindLikePair, dite_eq_right (by simp)]
    rw [List.drop_eq_nil_of_le (by simp)]
    rfl
  | succ k ih =>
    intro i hk hi
    have hi' : i < cs.size := by omega
    rw [normFindLikePair, dite_eq_left (by simp [hi'])]
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp only [decA_getElem]
    rw [PBCatcher.findLikeTermIdx.go, pred_snd_eq,
      scan_findIdx cs ls hs _ (i + 1) (by omega)]
    obtain ⟨h1, h2, -, -⟩ := scan_spec ls cs.size (ls[i]!) (i + 1) (by omega)
    split
    · rename_i hlt
      simp only
      rw [show i + 1 + (normScanNe ls cs.size (ls[i]!) (i + 1) - (i + 1)) =
        normScanNe ls cs.size (ls[i]!) (i + 1) by omega]
      rw [normFindLikePair_some]
    · rename_i hge
      simp only
      exact ih (i + 1) (by omega) (by omega)

/-! ### `normGeneralLoop` simulates the verified loop -/

/-- The arrays and degree `r` encode the constraint `C`. -/
def Enc (r : Array Nat × Array Nat × Nat) (C : Sat.PB.Constr) : Prop :=
  r.1.size = r.2.1.size ∧ decA r.1 r.2.1 = C.terms ∧ r.2.2 = C.degree

theorem generalLoop_eq : ∀ (fuel : Nat) (cs ls : Array Nat) (deg : Nat), cs.size = ls.size →
    pot (decA cs ls) ≤ fuel → Enc (normGeneralLoop cs ls deg fuel) (R (decA cs ls) deg)
  | 0, cs, ls, deg, _, h => absurd h (by have := pot_pos (decA cs ls); omega)
  | fuel + 1, cs, ls, deg, hs, hpot => by
    rw [normGeneralLoop]
    simp only
    rw [findZero_eq cs ls]
    cases hz : PBCatcher.findZeroIdx (decA cs ls) with
    | some idx =>
      have hidx : idx < cs.size := by
        have := findIdx?_lt _ _ _ hz; simpa using this
      have hp := pot_zero_step _ idx hz
      rw [← List.eraseIdx_eq_take_drop_succ, ← decA_erase cs ls idx hidx hs] at hp
      rw [R_zero_step _ deg idx hz, ← decA_erase cs ls idx hidx hs]
      exact generalLoop_eq fuel _ _ deg
        (by rw [natArr_size_erase _ _ hidx, natArr_size_erase _ _ (by omega), hs]) (by omega)
    | none =>
      simp only
      rw [findCompPair_eq cs ls hs deg _ 0 rfl (Nat.zero_le _), List.drop_zero]
      cases hc : PBCatcher.findValidCompPairIdx.go (decA cs ls) deg 0 (decA cs ls) with
      | some pq =>
        obtain ⟨pi, pj⟩ := pq
        have hc' : PBCatcher.findValidCompPairIdx (decA cs ls) deg = some (pi, pj) := hc
        obtain ⟨hi, hj, hij, hlit, hle, hR⟩ := R_cancel_step _ deg pi pj hz hc'
        simp only [decA_length] at hi hj
        simp only [decA_getElem] at hR hlit hle
        have hp := pot_cancel_step (decA cs ls) pi pj (by simpa using hi) (by simpa using hj)
          hij hz (cs[pi]! - min cs[pi]! cs[pj]!, litOfCode ls[pi]!)
          (cs[pj]! - min cs[pi]! cs[pj]!, litOfCode ls[pj]!) (by simp only; omega)
        rw [take_set_drop_set _ _ _ _ _ hij (by simpa using hj)] at hp
        have hset : decA ((cs.set! pi (cs[pi]! - min cs[pi]! cs[pj]!)).set! pj
            ((cs.set! pi (cs[pi]! - min cs[pi]! cs[pj]!))[pj]! - min cs[pi]! cs[pj]!)) ls =
            ((decA cs ls).set pi (cs[pi]! - min cs[pi]! cs[pj]!, litOfCode ls[pi]!)).set pj
              (cs[pj]! - min cs[pi]! cs[pj]!, litOfCode ls[pj]!) := by
          rw [decA_set _ _ _ _ (by simp; omega), decA_set _ _ _ _ hi,
            natArr_getElem!_set!]
          simp [Nat.ne_of_lt hij]
        simp only
        rw [hR, ← hset]
        exact generalLoop_eq fuel _ _ _ (by simp [hs]) (by rw [hset]; omega)
      | none =>
        have hc' : PBCatcher.findValidCompPairIdx (decA cs ls) deg = none := hc
        simp only
        rw [findLikePair_eq cs ls hs _ 0 rfl (Nat.zero_le _), List.drop_zero]
        cases hl : PBCatcher.findLikeTermIdx.go 0 (decA cs ls) with
        | some pq =>
          obtain ⟨qi, qj⟩ := pq
          have hl' : PBCatcher.findLikeTermIdx (decA cs ls) = some (qi, qj) := hl
          obtain ⟨hi, hj, hij, hlit, hR⟩ := R_merge_step _ deg qi qj hz hc' hl'
          simp only [decA_length] at hi hj
          simp only [decA_getElem] at hR hlit
          have hp := pot_merge_step (decA cs ls) qi qj (by simpa using hi) (by simpa using hj)
            hij (cs[qi]! + cs[qj]!, litOfCode ls[qi]!)
          rw [take_set_drop_erase _ _ _ _ hij (by simpa using hj)] at hp
          have hset : decA ((cs.set! qi (cs[qi]! + cs[qj]!)).eraseIdxIfInBounds qj)
              (ls.eraseIdxIfInBounds qj) =
              ((decA cs ls).set qi (cs[qi]! + cs[qj]!, litOfCode ls[qi]!)).eraseIdx qj := by
            rw [decA_erase _ _ _ (by simp; omega)
              (by simp [hs]), decA_set _ _ _ _ hi]
          simp only
          rw [hR, ← hset]
          exact generalLoop_eq fuel _ _ _
            (by rw [natArr_size_erase _ _ (by rw [natArr_size_set!]; omega),
              natArr_size_erase _ _ (by omega), natArr_size_set!, hs])
            (by rw [hset]; omega)
        | none =>
          have hl' : PBCatcher.findLikeTermIdx (decA cs ls) = none := hl
          rw [R_fix _ deg hz hc' hl']
          exact ⟨hs, rfl, rfl⟩

theorem normalizeArraysGeneral_eq (cs ls : Array Nat) (deg : Nat) (hs : cs.size = ls.size) :
    Enc (normalizeArraysGeneral cs ls deg) (R (decA cs ls) deg) := by
  unfold normalizeArraysGeneral
  apply generalLoop_eq _ _ _ _ hs
  have := pot_le (decA cs ls)
  simp at this; omega

/-! ### Zero coefficients do not matter for `R` -/

/-- A term with a nonzero coefficient. -/
def lv (t : Term) : Bool := t.1 != 0

theorem filter_eraseIdx_of_not {α : Type} (p : α → Bool) (t : List α) (k : Nat)
    (hk : k < t.length) (h : p t[k] = false) : (t.eraseIdx k).filter p = t.filter p := by
  have e : t = t.take k ++ t[k] :: t.drop (k + 1) := by
    conv => lhs; rw [← List.take_append_drop k t]
    rw [List.drop_eq_getElem_cons hk]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [e]
  rw [List.filter_append, List.filter_append, List.filter_cons, h]
  rfl

theorem R_filter : ∀ (n : Nat) (t : List Term) (d : Nat), t.length = n →
    R t d = R (t.filter lv) d := by
  intro n
  induction n with
  | zero => intro t d h; simp at h; subst h; rfl
  | succ n ih =>
    intro t d h
    cases hz : PBCatcher.findZeroIdx t with
    | some idx =>
      have hidx : idx < t.length := findIdx?_lt _ _ _ hz
      have h0 : t[idx].1 = 0 := by
        unfold PBCatcher.findZeroIdx at hz
        have := (List.findIdx?_eq_some_iff_getElem.mp hz).2.1
        simpa using this
      rw [R_zero_step t d idx hz, ih _ d (by simp [List.length_eraseIdx, hidx]; omega),
        filter_eraseIdx_of_not _ _ _ hidx (by simp [lv, h0])]
    | none =>
      rw [List.filter_eq_self.mpr]
      intro a ha
      have := (findZeroIdx_none_iff t).mp hz a ha
      simp [lv, this]

theorem R_filter' (t : List Term) (d : Nat) : R t d = R (t.filter lv) d :=
  R_filter _ t d rfl

/-! ### Phase A -/

theorem decA_push (cs ls : Array Nat) (a l : Nat) (hs : cs.size = ls.size) :
    decA (cs.push a) (ls.push l) = decA cs ls ++ [(a, litOfCode l)] := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [decA_getElem]
    simp only [decA_length, Array.size_push] at h1
    rw [List.getElem_append]
    split
    · rename_i hk
      simp only [decA_length] at hk
      simp only [decA_getElem, natArr_getElem!_eq, Array.getElem?_push]
      simp [Nat.ne_of_lt hk, show k ≠ ls.size by omega]
    · rename_i hk
      simp only [decA_length] at hk
      have : k = cs.size := by omega
      subst this
      rw [natArr_getElem!_eq, natArr_getElem!_eq, Array.getElem?_push, Array.getElem?_push]
      simp [hs]

private theorem phaseALoop_spec (coeffs lits : Array Nat) (k : Nat) (cs ls : Array Nat)
    (mx : Nat) (h1 : cs.size = ls.size)
    (h2 : decA cs ls = ((decA coeffs lits).take k).filter lv) :
    (normPhaseALoop coeffs lits k cs ls mx).1.size =
        (normPhaseALoop coeffs lits k cs ls mx).2.1.size ∧
      decA (normPhaseALoop coeffs lits k cs ls mx).1 (normPhaseALoop coeffs lits k cs ls mx).2.1 =
        (decA coeffs lits).filter lv := by
  rw [normPhaseALoop]
  by_cases hk : k < coeffs.size
  · rw [dite_eq_left hk]
    dsimp only
    have htake : (decA coeffs lits).take (k + 1) =
        (decA coeffs lits).take k ++ [(coeffs[k]!, litOfCode lits[k]!)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp only [decA_length]; omega)]
      simp
    by_cases ha : (coeffs[k]! != 0) = true
    · rw [ite_eq_left ha]
      have ha' : coeffs[k]! ≠ 0 := by simpa using ha
      apply phaseALoop_spec coeffs lits (k + 1)
      · simp [h1]
      · rw [decA_push _ _ _ _ h1, h2, htake, List.filter_append,
          List.filter_cons_of_pos (by simpa [lv] using ha'), List.filter_nil]
    · rw [ite_eq_right ha]
      have ha' : coeffs[k]! = 0 := by simpa using ha
      apply phaseALoop_spec coeffs lits (k + 1) cs ls mx h1
      rw [h2, htake, List.filter_append]
      simp [lv, ha']
  · rw [dite_eq_right hk]
    refine ⟨h1, ?_⟩
    rw [h2, List.take_of_length_le (by simp only [decA_length]; omega)]
termination_by coeffs.size - k

theorem phaseA_spec (coeffs lits : Array Nat) :
    (normPhaseA coeffs lits).1.size = (normPhaseA coeffs lits).2.1.size ∧
    decA (normPhaseA coeffs lits).1 (normPhaseA coeffs lits).2.1 =
      (decA coeffs lits).filter lv :=
  phaseALoop_spec coeffs lits 0 _ _ 0 (by simp [Array.mkEmpty]) (by simp [Array.mkEmpty, decA])

/-! ### Ranks: positions of live terms in the zero-free list -/

/-- Number of live terms before position `P`. -/
def rank (T : List Term) (P : Nat) : Nat := (T.take P).countP lv

@[simp] theorem rank_zero (T : List Term) : rank T 0 = 0 := by simp [rank]

theorem rank_cons_succ (y : Term) (T : List Term) (P : Nat) :
    rank (y :: T) (P + 1) = rank T P + (if lv y then 1 else 0) := by
  simp only [rank, List.take_succ_cons, List.countP_cons]

theorem rank_getElem : ∀ (T : List Term) (P : Nat) (hP : P < T.length), lv T[P] = true →
    ∃ h : rank T P < (T.filter lv).length, (T.filter lv)[rank T P] = T[P]
  | [], _, hP, _ => by simp at hP
  | y :: T, 0, _, hl => by
    simp only [List.getElem_cons_zero] at hl
    simp [hl]
  | y :: T, P + 1, hP, hl => by
    simp only [List.getElem_cons_succ] at hl ⊢
    obtain ⟨h1, h2⟩ := rank_getElem T P (by simpa using hP) hl
    rw [rank_cons_succ]
    by_cases hy : lv y = true
    · simp only [List.filter_cons, hy, ite_true]
      exact ⟨by simpa using h1, by simpa using h2⟩
    · simp only [List.filter_cons, hy]
      exact ⟨by simpa using h1, by simpa using h2⟩

theorem exists_rank : ∀ (T : List Term) (r : Nat), r < (T.filter lv).length →
    ∃ P, ∃ h : P < T.length, lv T[P] = true ∧ rank T P = r
  | [], _, h => by simp at h
  | y :: T, r, h => by
    by_cases hy : lv y = true
    · simp only [List.filter_cons, hy, ite_true, List.length_cons] at h
      cases r with
      | zero => exact ⟨0, by simp, by simpa using hy, by simp⟩
      | succ r =>
        obtain ⟨P, hP, hl, hr⟩ := exists_rank T r (by omega)
        exact ⟨P + 1, by simpa using hP, by simpa using hl, by rw [rank_cons_succ, hr]; simp [hy]⟩
    · simp only [List.filter_cons, hy] at h
      obtain ⟨P, hP, hl, hr⟩ := exists_rank T r (by simpa using h)
      exact ⟨P + 1, by simpa using hP, by simpa using hl, by rw [rank_cons_succ, hr]; simp [hy]⟩

theorem rank_mono : ∀ (T : List Term) (P Q : Nat), P ≤ Q → rank T P ≤ rank T Q
  | [], _, _, _ => by simp [rank]
  | _ :: _, 0, _, _ => by simp
  | _ :: _, _ + 1, 0, h => by omega
  | y :: T, P + 1, Q + 1, h => by
    rw [rank_cons_succ, rank_cons_succ]
    have := rank_mono T P Q (by omega)
    omega

theorem rank_lt : ∀ (T : List Term) (P Q : Nat) (hP : P < T.length), P < Q → lv T[P] = true →
    rank T P < rank T Q
  | [], _, _, hP, _, _ => by simp at hP
  | y :: T, 0, Q + 1, _, _, hl => by
    simp only [List.getElem_cons_zero] at hl
    rw [rank_cons_succ]; simp [hl]
  | _ :: _, _, 0, _, h, _ => by omega
  | y :: T, P + 1, Q + 1, hP, h, hl => by
    rw [rank_cons_succ, rank_cons_succ]
    have := rank_lt T P Q (by simpa using hP) (by omega) (by simpa using hl)
    omega

theorem filter_set : ∀ (T : List Term) (P : Nat) (x : Term) (hP : P < T.length),
    lv T[P] = true →
    (T.set P x).filter lv = if lv x then (T.filter lv).set (rank T P) x
      else (T.filter lv).eraseIdx (rank T P)
  | [], _, _, hP, _ => by simp at hP
  | y :: T, 0, x, _, hl => by
    simp only [List.getElem_cons_zero] at hl
    by_cases hx : lv x = true <;> simp [hl, hx]
  | y :: T, P + 1, x, hP, hl => by
    simp only [List.getElem_cons_succ] at hl
    have ih := filter_set T P x (by simpa using hP) hl
    rw [List.set_cons_succ, rank_cons_succ]
    by_cases hy : lv y = true
    · simp only [List.filter_cons, hy, ite_true, ih]
      by_cases hx : lv x = true <;> simp [hx]
    · simp only [List.filter_cons, hy, ih]
      by_cases hx : lv x = true <;> simp [hx]

theorem rank_set : ∀ (T : List Term) (P Q : Nat) (x : Term) (hP : P < T.length), P < Q →
    lv T[P] = true → rank (T.set P x) Q + 1 = rank T Q + (if lv x then 1 else 0)
  | [], _, _, _, hP, _, _ => by simp at hP
  | _ :: _, _, 0, _, _, h, _ => by omega
  | y :: T, 0, Q + 1, x, _, _, hl => by
    rw [List.set_cons_zero, rank_cons_succ, rank_cons_succ]
    simp only [List.getElem_cons_zero] at hl
    simp only [hl, ite_true]
    omega
  | y :: T, P + 1, Q + 1, x, hP, h, hl => by
    rw [List.set_cons_succ, rank_cons_succ, rank_cons_succ]
    simp only [List.getElem_cons_succ] at hl
    have := rank_set T P Q x (by simpa using hP) (by omega) hl
    omega

theorem rank_all_live : ∀ (U : List Term), (∀ t ∈ U, lv t = true) → ∀ r, r ≤ U.length →
    rank U r = r
  | [], _, r, h => by simp at h; subst h; simp
  | _ :: _, _, 0, _ => by simp
  | y :: U, hU, r + 1, h => by
    rw [rank_cons_succ, rank_all_live U (fun t ht => hU t (List.mem_cons_of_mem _ ht)) r
      (by simpa using h)]
    simp [hU y (List.mem_cons_self ..)]

theorem filter_live_all (T : List Term) : ∀ t ∈ T.filter lv, lv t = true := by
  intro t ht
  exact (List.mem_filter.mp ht).2

/-- Setting two live positions commutes with dropping the zero terms. -/
theorem filter_set_set (T : List Term) (i j : Nat) (hij : i < j) (hj : j < T.length)
    (hli : lv (T[i]'(by omega)) = true) (hlj : lv T[j] = true) (x y : Term) :
    ((T.set i x).set j y).filter lv =
      (((T.filter lv).set (rank T i) x).set (rank T j) y).filter lv := by
  obtain ⟨hri, -⟩ := rank_getElem T i (by omega) hli
  obtain ⟨hrj, -⟩ := rank_getElem T j hj hlj
  have hrij : rank T i < rank T j := rank_lt T i j (by omega) hij hli
  have hU := filter_live_all T
  have hTj : lv ((T.set i x)[j]'(by simpa using hj)) = true := by
    rw [List.getElem_set, ite_eq_right (by omega)]; exact hlj
  have hUj' : lv (((T.filter lv).set (rank T i) x)[rank T j]'(by simpa using hrj)) = true := by
    rw [List.getElem_set, ite_eq_right (by omega)]; exact hU _ (List.getElem_mem _)
  rw [filter_set (T.set i x) j y (by simpa using hj) hTj,
    filter_set ((T.filter lv).set (rank T i) x) (rank T j) y (by simpa using hrj) hUj',
    filter_set T i x (by omega) hli,
    filter_set (T.filter lv) (rank T i) x hri (hU _ (List.getElem_mem _)),
    List.filter_eq_self.mpr (fun t ht => hU t ht),
    rank_all_live _ hU (rank T i) (Nat.le_of_lt hri)]
  have e1 := rank_set T i j x (by omega) hij hli
  have e2 := rank_set (T.filter lv) (rank T i) (rank T j) x hri hrij
    (hU _ (List.getElem_mem hri))
  rw [rank_all_live _ hU (rank T j) (Nat.le_of_lt hrj)] at e2
  have e : rank (T.set i x) j = rank ((T.filter lv).set (rank T i) x) (rank T j) := by omega
  rw [e]

/-! ### Sufficient conditions for the verified pair searches -/

theorem fvc_go_some (U : List Term) (d i j : Nat) (hij : i < j) (hj : j < U.length)
    (hlit : U[j].2 = (U[i]'(by omega)).2.negate) (hle : min (U[i]'(by omega)).1 U[j].1 ≤ d)
    (hfirst : ∀ r (hr : r < U.length), i < r → r < j → U[r].2 ≠ (U[i]'(by omega)).2.negate)
    (hbefore : ∀ p (hp : p < U.length) r (hr : r < U.length), p < i → p < r →
      U[r].2 ≠ U[p].2.negate) :
    ∀ k s, i - s = k → s ≤ i →
      PBCatcher.findValidCompPairIdx.go U d s (U.drop s) = some (i, j) := by
  intro k
  induction k with
  | zero =>
    intro s hk hs
    have : s = i := by omega
    subst this
    rw [List.drop_eq_getElem_cons (by omega)]
    rw [show U[s] = (U[s].1, U[s].2) from rfl, PBCatcher.findValidCompPairIdx.go, pred_snd_eq]
    have hf : (U.drop (s + 1)).findIdx? (fun t => t.2 == U[s].2.negate) = some (j - s - 1) := by
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by simp; omega, ?_, ?_⟩
      · simp only [List.getElem_drop]
        simp [show s + 1 + (j - s - 1) = j by omega, hlit]
      · intro r hr
        simp only [List.getElem_drop, beq_iff_eq]
        exact hfirst (s + 1 + r) (by omega) (by omega) (by omega)
    rw [hf]
    simp only
    rw [show s + 1 + (j - s - 1) = j by omega, getElem!_pos U j hj]
    exact ite_eq_left hle
  | succ k ih =>
    intro s hk hs
    rw [List.drop_eq_getElem_cons (by omega)]
    rw [show U[s] = (U[s].1, U[s].2) from rfl, PBCatcher.findValidCompPairIdx.go, pred_snd_eq]
    have hf : (U.drop (s + 1)).findIdx? (fun t => t.2 == U[s].2.negate) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro t ht
      rw [List.mem_iff_getElem] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      simp only [List.getElem_drop]
      simp at hr
      simpa using hbefore s (by omega) (s + 1 + r) (by omega) (by omega) (by omega)
    rw [hf]
    exact ih (s + 1) (by omega) (by omega)

theorem fvc_go_none (U : List Term) (d : Nat)
    (h : ∀ p (hp : p < U.length) r (hr : r < U.length), p < r → U[r].2 ≠ U[p].2.negate) :
    ∀ k s, U.length - s = k → PBCatcher.findValidCompPairIdx.go U d s (U.drop s) = none := by
  intro k
  induction k with
  | zero =>
    intro s hk
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro s hk
    rw [List.drop_eq_getElem_cons (by omega)]
    rw [show U[s] = (U[s].1, U[s].2) from rfl, PBCatcher.findValidCompPairIdx.go, pred_snd_eq]
    have hf : (U.drop (s + 1)).findIdx? (fun t => t.2 == U[s].2.negate) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro t ht
      rw [List.mem_iff_getElem] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      simp only [List.getElem_drop]
      simp at hr
      simpa using h s (by omega) (s + 1 + r) (by omega) (by omega)
    rw [hf]
    exact ih (s + 1) (by omega)

theorem fvc_none (U : List Term) (d : Nat)
    (h : ∀ p (hp : p < U.length) r (hr : r < U.length), p < r → U[r].2 ≠ U[p].2.negate) :
    PBCatcher.findValidCompPairIdx U d = none :=
  fvc_go_none U d h _ 0 rfl

-- duplicate of a private lemma in Reflect.lean (Reflect.lean is precompiled and cannot import this module)
private theorem findLikeTermIdx_go_none_nodup :
    ∀ (ts : List Term) (i : Nat), PBCatcher.findLikeTermIdx.go i ts = none →
      (ts.map Prod.snd).Nodup
  | [], _, _ => List.nodup_nil
  | (a, l) :: rest, i, h => by
    simp only [PBCatcher.findLikeTermIdx.go] at h
    cases hf : rest.findIdx? (fun (_, l') => l' == l) with
    | some _ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, findLikeTermIdx_go_none_nodup rest (i + 1) h⟩
      intro hmem
      obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hmem
      have := List.findIdx?_eq_none_iff.mp hf t ht
      simp [hteq] at this

/-! ### Merging like terms into their first occurrence -/

/-- Add a term to an accumulator of terms with pairwise distinct literals: into
the entry of its literal, or appended. -/
def mstep (acc : List Term) (t : Term) : List Term :=
  match acc.findIdx? (fun u => u.2 == t.2) with
  | some s => acc.set s (acc[s]!.1 + t.1, t.2)
  | none => acc ++ [t]

/-- Like terms merged into their first occurrence. -/
def mergeFirst (U : List Term) : List Term := U.foldl mstep []

def dstep (acc : List Sat.PB.Literal) (l : Sat.PB.Literal) : List Sat.PB.Literal :=
  if l ∈ acc then acc else acc ++ [l]

/-- Distinct literals in order of first occurrence. -/
def dedup (L : List Sat.PB.Literal) : List Sat.PB.Literal := L.foldl dstep []

/-- Sum of the coefficients of literal `l`. -/
def sumOf (l : Sat.PB.Literal) (U : List Term) : Nat :=
  ((U.filter (fun t => t.2 == l)).map (·.1)).sum

theorem sumOf_nil (l : Sat.PB.Literal) : sumOf l [] = 0 := rfl

theorem sumOf_append (l : Sat.PB.Literal) (U V : List Term) :
    sumOf l (U ++ V) = sumOf l U + sumOf l V := by
  simp [sumOf, List.filter_append]

theorem sumOf_cons (l : Sat.PB.Literal) (t : Term) (U : List Term) :
    sumOf l (t :: U) = (if t.2 = l then t.1 else 0) + sumOf l U := by
  by_cases h : t.2 = l <;> simp [sumOf, h]

theorem sumOf_not_mem (l : Sat.PB.Literal) (U : List Term) (h : l ∉ U.map (·.2)) :
    sumOf l U = 0 := by
  induction U with
  | nil => rfl
  | cons t U ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [sumOf_cons, ih h.2, ite_eq_right (Ne.symm h.1)]

theorem dedupFrom_spec : ∀ (L acc : List Sat.PB.Literal), acc.Nodup →
    (L.foldl dstep acc).Nodup ∧ ∀ l, l ∈ L.foldl dstep acc ↔ l ∈ acc ∨ l ∈ L
  | [], acc, h => ⟨h, fun l => by simp⟩
  | x :: L, acc, h => by
    have hn : (dstep acc x).Nodup := by
      unfold dstep; split
      · exact h
      · rename_i hx
        rw [List.nodup_append]
        refine ⟨h, by simp, ?_⟩
        intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hx ha
    obtain ⟨h1, h2⟩ := dedupFrom_spec L (dstep acc x) hn
    refine ⟨h1, fun l => ?_⟩
    rw [List.foldl_cons, h2]
    unfold dstep
    split
    · rename_i hx
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl hx
        · exact Or.inr h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem dedup_nodup (L : List Sat.PB.Literal) : (dedup L).Nodup :=
  (dedupFrom_spec L [] List.nodup_nil).1

theorem mem_dedup (L : List Sat.PB.Literal) (l : Sat.PB.Literal) : l ∈ dedup L ↔ l ∈ L := by
  rw [dedup, (dedupFrom_spec L [] List.nodup_nil).2]; simp

theorem dedup_append_single (L : List Sat.PB.Literal) (x : Sat.PB.Literal) :
    dedup (L ++ [x]) = dstep (dedup L) x := by
  simp [dedup, List.foldl_append]

theorem mergeFirst_append_single (U : List Term) (t : Term) :
    mergeFirst (U ++ [t]) = mstep (mergeFirst U) t := by
  simp [mergeFirst, List.foldl_append]

/-- Characterization: the distinct literals in order of first occurrence, each
with the sum of its coefficients. -/
theorem nodup_getElem_inj {α : Type} {L : List α} (h : L.Nodup) {i j : Nat} (hi : i < L.length)
    (hj : j < L.length) (e : L[i] = L[j]) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd e (List.pairwise_iff_getElem.mp h i j hi hj hij)
  · exact hij
  · exact absurd e.symm (List.pairwise_iff_getElem.mp h j i hj hi hij)

theorem map_eraseIdx' {α β : Type} (f : α → β) (l : List α) (k : Nat) :
    (l.eraseIdx k).map f = (l.map f).eraseIdx k := by
  simp [List.eraseIdx_eq_take_drop_succ, List.map_take, List.map_drop]

theorem mergeFirst_char_aux : ∀ (n : Nat) (U : List Term), U.length = n →
    mergeFirst U = (dedup (U.map (·.2))).map (fun l => (sumOf l U, l)) := by
  intro n
  induction n with
  | zero => intro U h; simp at h; subst h; rfl
  | succ n ihn =>
    intro W hW
    have hne : W ≠ [] := by intro e; subst e; simp at hW
    obtain ⟨U, t, rfl⟩ : ∃ U t, W = U ++ [t] :=
      ⟨W.dropLast, W.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have ih := ihn U (by simp at hW; omega)
    rw [mergeFirst_append_single, ih, List.map_append, List.map_singleton, dedup_append_single]
    have hnd := dedup_nodup (U.map (·.2))
    unfold mstep dstep
    rw [List.findIdx?_map]
    by_cases hmem : t.2 ∈ dedup (U.map (·.2))
    · rw [ite_eq_left hmem]
      obtain ⟨s, hs, hst⟩ := List.mem_iff_getElem.mp hmem
      have hf : (dedup (U.map (·.2))).findIdx?
          ((fun u : Term => u.2 == t.2) ∘ fun l => (sumOf l U, l)) = some s := by
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨hs, by simp [hst], ?_⟩
        intro j hj
        simp only [Function.comp, beq_iff_eq]
        intro e
        have := nodup_getElem_inj hnd _ _ (e.trans hst.symm)
        omega
      rw [hf]
      simp only
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_set, List.getElem_map]
        split
        · rename_i hk
          subst hk
          rw [getElem!_pos _ _ (by simpa using hs)]
          simp [sumOf_append, sumOf_cons, sumOf_nil, hst]
        · rename_i hk
          have hne : (dedup (U.map (·.2)))[k]'(by simpa using h2) ≠ t.2 := by
            intro e
            have := nodup_getElem_inj hnd _ _ (e.trans hst.symm)
            omega
          simp [sumOf_append, sumOf_cons, sumOf_nil, Ne.symm hne]
    · rw [ite_eq_right hmem]
      have hf : (dedup (U.map (·.2))).findIdx?
          ((fun u : Term => u.2 == t.2) ∘ fun l => (sumOf l U, l)) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro l hl
        simp only [Function.comp]
        rw [beq_eq_false_iff_ne]
        intro e; subst e; exact hmem hl
      rw [hf]
      simp only [List.map_append, List.map_cons, List.map_nil]
      have h0 : sumOf t.2 U = 0 := sumOf_not_mem _ _ (fun h => hmem ((mem_dedup _ _).2 h))
      congr 1
      · apply List.map_congr_left
        intro l hl
        have hne : t.2 ≠ l := fun e => hmem (e ▸ hl)
        simp [sumOf_append, sumOf_cons, sumOf_nil, hne]
      · simp [sumOf_append, sumOf_cons, sumOf_nil, h0]

theorem map_snd_set_self (U : List Term) (i : Nat) (hi : i < U.length) :
    (U.map (·.2)).set i U[i].2 = U.map (·.2) := by
  have : U[i].2 = (U.map (·.2))[i]'(by simpa using hi) := by simp
  rw [this, List.set_getElem_self]

theorem mergeFirst_char (U : List Term) :
    mergeFirst U = (dedup (U.map (·.2))).map (fun l => (sumOf l U, l)) :=
  mergeFirst_char_aux _ U rfl

theorem dedup_erase_dup (L : List Sat.PB.Literal) (i j : Nat) (hij : i < j) (hj : j < L.length)
    (h : L[j] = L[i]'(by omega)) : dedup (L.eraseIdx j) = dedup L := by
  have e : L = L.take j ++ L[j] :: L.drop (j + 1) := by
    conv => lhs; rw [← List.take_append_drop j L]
    rw [List.drop_eq_getElem_cons hj]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [e]
  simp only [dedup, List.foldl_append, List.foldl_cons]
  have hmem : L[j] ∈ (L.take j).foldl dstep [] := by
    rw [(dedupFrom_spec _ [] List.nodup_nil).2]
    right
    rw [h, List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  simp only [dstep] at hmem ⊢
  rw [ite_eq_left hmem]

theorem mergeFirst_merge (U : List Term) (i j : Nat) (hij : i < j) (hj : j < U.length)
    (hlit : U[j].2 = (U[i]'(by omega)).2) :
    mergeFirst ((U.set i ((U[i]'(by omega)).1 + U[j].1, (U[i]'(by omega)).2)).eraseIdx j) =
      mergeFirst U := by
  rw [mergeFirst_char, mergeFirst_char]
  have hmap : ((U.set i ((U[i]'(by omega)).1 + U[j].1, (U[i]'(by omega)).2)).eraseIdx j).map
      (·.2) = (U.map (·.2)).eraseIdx j := by
    rw [map_eraseIdx', List.map_set, map_snd_set_self U i (by omega)]
  rw [hmap, dedup_erase_dup (U.map (·.2)) i j hij (by simpa using hj) (by simpa using hlit)]
  apply List.map_congr_left
  intro l _
  congr 1
  have hd := list_two_point_decomp U i j (by omega) hj hij
  have h1 : (U.take i).length = i := by simp; omega
  have h2 : ((U.drop (i + 1)).take (j - i - 1)).length = j - i - 1 := by simp; omega
  have hse := set_erase_two (U.take i) ((U.drop (i + 1)).take (j - i - 1)) (U.drop (j + 1))
    (U[i]'(by omega)) U[j] ((U[i]'(by omega)).1 + U[j].1, (U[i]'(by omega)).2)
  rw [h1, h2, show i + 1 + (j - i - 1) = j by omega, ← hd] at hse
  rw [hse]
  conv => rhs; rw [hd]
  simp only [sumOf_append, sumOf_cons]
  rw [hlit]
  split <;> omega

theorem foldl_mstep_nodup : ∀ (U acc : List Term), (∀ t ∈ U, ∀ a ∈ acc, a.2 ≠ t.2) →
    (U.map (·.2)).Nodup → U.foldl mstep acc = acc ++ U
  | [], acc, _, _ => by simp
  | t :: U, acc, hd, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hstep : mstep acc t = acc ++ [t] := by
      unfold mstep
      rw [List.findIdx?_eq_none_iff.mpr]
      intro a ha
      simpa using hd t (List.mem_cons_self ..) a ha
    rw [List.foldl_cons, hstep, foldl_mstep_nodup U (acc ++ [t]) ?_ hn.2]
    · simp
    · intro t' ht' a ha
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · exact hd t' (List.mem_cons_of_mem _ ht') a ha
      · rw [List.mem_singleton] at ha; subst ha
        intro e; exact hn.1 (e ▸ List.mem_map_of_mem ht')

/-- No complementary pair among the literals. -/
def NoComp (U : List Term) : Prop := (U.map (·.2)).Pairwise (fun l l' => l' ≠ l.negate)

/-- Without zero coefficients and complementary pairs, the verified loop only
merges like terms. -/
theorem R_merge_all : ∀ (n : Nat) (U : List Term) (d : Nat), U.length = n →
    (∀ t ∈ U, lv t = true) → NoComp U → R U d = ⟨mergeFirst U, d⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U d hn hlv hnc
    have hz : PBCatcher.findZeroIdx U = none := by
      rw [findZeroIdx_none_iff]
      intro t ht; simpa [lv] using hlv t ht
    have hc : PBCatcher.findValidCompPairIdx U d = none := by
      apply fvc_none
      intro p hp r hr hpr
      have := List.pairwise_iff_getElem.mp hnc p r (by simpa using hp) (by simpa using hr) hpr
      simpa using this
    cases hl : PBCatcher.findLikeTermIdx U with
    | none =>
      rw [R_fix U d hz hc hl]
      have hnd := findLikeTermIdx_go_none_nodup U 0 hl
      rw [mergeFirst, foldl_mstep_nodup U [] (by simp) hnd]
      rfl
    | some pq =>
      obtain ⟨i, j⟩ := pq
      obtain ⟨hi, hj, hij, hlit, hR⟩ := R_merge_step U d i j hz hc hl
      rw [hR]
      have hlen : ((U.set i (U[i].1 + U[j].1, U[i].2)).eraseIdx j).length = n - 1 := by
        rw [List.length_eraseIdx, List.length_set, ite_eq_left hj, hn]
      rw [ih (n - 1) (by omega) _ d hlen, mergeFirst_merge U i j hij hj hlit]
      · intro t ht
        have ht' := List.mem_of_mem_eraseIdx ht
        rcases List.mem_or_eq_of_mem_set ht' with ht'' | ht''
        · exact hlv t ht''
        · subst ht''
          have := hlv _ (List.getElem_mem hi)
          simp only [lv, bne_iff_ne, ne_eq, Nat.add_eq_zero_iff, not_and] at this ⊢
          omega
      · unfold NoComp at hnc ⊢
        have hmap : ((U.set i (U[i].1 + U[j].1, U[i].2)).eraseIdx j).map (·.2) =
            (U.map (·.2)).eraseIdx j := by
          rw [map_eraseIdx', List.map_set, map_snd_set_self U i hi]
        rw [hmap]
        exact hnc.sublist (List.eraseIdx_sublist _ _)

/-! ### Phase C computes `mergeFirst` of the live terms -/

theorem natArr_getElem!_push (a : Array Nat) (x s : Nat) :
    (a.push x)[s]! = if s < a.size then a[s]! else if s = a.size then x else 0 := by
  simp only [natArr_getElem!_eq, Array.getElem?_push]
  by_cases h1 : s < a.size
  · simp [h1, Nat.ne_of_lt h1]
  · by_cases h2 : s = a.size
    · simp [h2]
    · simp [h1, h2]

theorem take_succ_decA (cs ls : Array Nat) (k : Nat) (hk : k < cs.size) :
    (decA cs ls).take (k + 1) = (decA cs ls).take k ++ [(cs[k]!, litOfCode ls[k]!)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
  simp

/-- Invariant of the phase C loop after `k` positions. -/
def CInv (cs ls : Array Nat) (n L k : Nat) (b : MProd (Array Nat) (MProd (Array Nat) (Array Nat))) :
    Prop :=
  b.fst.size = b.snd.fst.size ∧ b.fst.size ≤ k ∧ b.snd.snd.size = L ∧
  decA b.fst b.snd.fst = mergeFirst (((decA cs ls).take k).filter lv) ∧
  ∀ l, l < L →
    (b.snd.snd[l]! < b.fst.size ∧ b.snd.fst[b.snd.snd[l]!]! = l ∧
      ∀ s, s < b.snd.snd[l]! → b.snd.fst[s]! ≠ l) ∨
    (b.snd.snd[l]! = n ∧ ∀ s, s < b.snd.fst.size → b.snd.fst[s]! ≠ l)

theorem phaseC_spec (cs ls : Array Nat) (n L : Nat) (hcs : cs.size = n)
    (hL : ∀ k : Nat, ls[k]! < L) :
    (normPhaseC cs ls n L).1.size = (normPhaseC cs ls n L).2.size ∧
    decA (normPhaseC cs ls n L).1 (normPhaseC cs ls n L).2 =
      mergeFirst ((decA cs ls).filter lv) := by
  simp only [normPhaseC, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  simp only [normIte_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run_pure, Id.run_bind,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have H := normFoldl_range'_inv (CInv cs ls n L)
    (fun b a =>
      if (cs[a]! != 0) = true then
        if (b.snd.snd[ls[a]!]! == n) = true then
          ⟨b.fst.push cs[a]!, b.snd.fst.push ls[a]!, b.snd.snd.set! ls[a]! b.fst.size⟩
        else ⟨b.fst.set! b.snd.snd[ls[a]!]! (b.fst[b.snd.snd[ls[a]!]!]! + cs[a]!), b.snd.fst,
          b.snd.snd⟩
      else ⟨b.fst, b.snd.fst, b.snd.snd⟩)
    0 n ⟨Array.mkEmpty n, Array.mkEmpty n, Array.replicate L n⟩
    (by
      refine ⟨rfl, by simp [Array.mkEmpty], by simp, by simp [decA, Array.mkEmpty, mergeFirst], ?_⟩
      intro l hl
      right
      refine ⟨by simp [hl], ?_⟩
      intro s hs; simp [Array.mkEmpty] at hs)
    (by
      intro k b _ hk ⟨h1, h2, h3, h4, h5⟩
      have hkn : k < cs.size := by omega
      rw [Nat.zero_add] at hk
      split
      · rename_i ha
        have ha' : cs[k]! ≠ 0 := by simpa using ha
        have hl := hL k
        have hfilt : ((decA cs ls).take (k + 1)).filter lv =
            ((decA cs ls).take k).filter lv ++ [(cs[k]!, litOfCode ls[k]!)] := by
          rw [take_succ_decA cs ls k hkn, List.filter_append]
          simp [lv, ha']
        split
        · rename_i hs
          have hs' : b.snd.snd[ls[k]!]! = n := by simpa using hs
          have hsec : ∀ s, s < b.snd.fst.size → b.snd.fst[s]! ≠ ls[k]! := by
            rcases h5 _ hl with ⟨hlt, -, -⟩ | ⟨-, hne⟩
            · omega
            · exact hne
          refine ⟨by simp [h1], by simp; omega, by simp [h3], ?_, ?_⟩
          · dsimp only
            rw [decA_push _ _ _ _ h1, hfilt, mergeFirst_append_single, ← h4]
            unfold mstep
            rw [List.findIdx?_eq_none_iff.mpr]
            intro u hu
            rw [List.mem_iff_getElem] at hu
            obtain ⟨s, hsl, rfl⟩ := hu
            simp only [decA_getElem, decA_length] at hsl ⊢
            rw [litOfCode_beq]
            simpa using hsec s (by omega)
          · intro l' hl'
            dsimp only
            by_cases hll : ls[k]! = l'
            · subst hll
              left
              rw [natArr_getElem!_set!, ite_eq_left ⟨rfl, by omega⟩]
              refine ⟨by simp, ?_, ?_⟩
              · rw [natArr_getElem!_push, ite_eq_right (by omega), ite_eq_left (by omega)]
              · intro s hs
                rw [natArr_getElem!_push, ite_eq_left (by omega)]
                exact hsec s (by omega)
            · rw [natArr_getElem!_set!, ite_eq_right (fun h => hll h.1)]
              rcases h5 l' hl' with ⟨hlt, heq, hbefore⟩ | ⟨heq, hne⟩
              · left
                refine ⟨by simp; omega, ?_, ?_⟩
                · rw [natArr_getElem!_push, ite_eq_left (by omega)]; exact heq
                · intro s hs
                  rw [natArr_getElem!_push, ite_eq_left (by omega)]
                  exact hbefore s hs
              · right
                refine ⟨heq, ?_⟩
                intro s hs
                rw [natArr_getElem!_push]
                split
                · exact hne s (by omega)
                · rw [ite_eq_left (by simp at hs; omega)]; exact hll
        · rename_i hs
          have hs' : b.snd.snd[ls[k]!]! ≠ n := by simpa using hs
          obtain ⟨hlt, heq, hbefore⟩ : b.snd.snd[ls[k]!]! < b.fst.size ∧
              b.snd.fst[b.snd.snd[ls[k]!]!]! = ls[k]! ∧
              ∀ s, s < b.snd.snd[ls[k]!]! → b.snd.fst[s]! ≠ ls[k]! := by
            rcases h5 _ hl with h | ⟨h, -⟩
            · exact h
            · exact absurd h hs'
          refine ⟨by simp [h1], by simp; omega, h3, ?_, ?_⟩
          · dsimp only
            rw [decA_set _ _ _ _ hlt, hfilt, mergeFirst_append_single, ← h4]
            unfold mstep
            have hf : (decA b.fst b.snd.fst).findIdx? (fun u => u.2 == litOfCode ls[k]!) =
                some b.snd.snd[ls[k]!]! := by
              rw [List.findIdx?_eq_some_iff_getElem]
              refine ⟨by simpa using hlt, ?_, ?_⟩
              · simp [heq]
              · intro s hs
                simp only [decA_getElem, litOfCode_beq]
                simpa using hbefore s hs
            rw [hf]
            simp only
            rw [getElem!_pos (decA b.fst b.snd.fst) _ (by simpa using hlt), decA_getElem, heq]
          · intro l' hl'
            dsimp only
            simp only [natArr_size_set!]
            exact h5 l' hl'
      · rename_i ha
        have ha' : cs[k]! = 0 := by simpa using ha
        refine ⟨h1, Nat.le_succ_of_le h2, h3, ?_, h5⟩
        rw [h4, take_succ_decA cs ls k hkn, List.filter_append]
        simp [lv, ha'])
  -- Lean 4.36 packs the loop state as `(slot, outC, outL)`; the invariant is
  -- stated on the 4.30 order `⟨outC, outL, slot⟩` and transported by `foldl_hom`.
  rw [show (Array.replicate L n, Array.mkEmpty n, Array.mkEmpty n) =
      (fun (b : MProd (Array Nat) (MProd (Array Nat) (Array Nat))) => (b.snd.snd, b.fst, b.snd.fst))
        ⟨Array.mkEmpty n, Array.mkEmpty n, Array.replicate L n⟩ from rfl,
    List.foldl_hom (fun (b : MProd (Array Nat) (MProd (Array Nat) (Array Nat))) =>
      (b.snd.snd, b.fst, b.snd.fst)) (g₁ := fun b a =>
      if (cs[a]! != 0) = true then
        if (b.snd.snd[ls[a]!]! == n) = true then
          ⟨b.fst.push cs[a]!, b.snd.fst.push ls[a]!, b.snd.snd.set! ls[a]! b.fst.size⟩
        else ⟨b.fst.set! b.snd.snd[ls[a]!]! (b.fst[b.snd.snd[ls[a]!]!]! + cs[a]!), b.snd.fst,
          b.snd.snd⟩
      else ⟨b.fst, b.snd.fst, b.snd.snd⟩)
      (fun x y => by dsimp only; split <;> (try split) <;> rfl)]
  simp only [Nat.zero_add] at H
  unfold CInv at H
  rw [List.take_of_length_le (by simp; omega)] at H
  exact ⟨H.1, H.2.2.2.1⟩

/-! ### Occurrence chains -/

/-- Invariant of the `normChains` loop after `k` steps (positions `≥ n - k` done). -/
def ChInv (ls : Array Nat) (n L k : Nat) (head nextSame : Array Nat) : Prop :=
  head.size = L ∧ nextSame.size = n ∧
  (∀ l, l < L → n - k ≤ head[l]! ∧ head[l]! ≤ n ∧ (head[l]! < n → ls[head[l]!]! = l) ∧
    ∀ q, n - k ≤ q → q < head[l]! → ls[q]! ≠ l) ∧
  (∀ p, n - k ≤ p → p < n → p < nextSame[p]! ∧ nextSame[p]! ≤ n ∧
    (nextSame[p]! < n → ls[nextSame[p]!]! = ls[p]!) ∧ ∀ q, p < q → q < nextSame[p]! → ls[q]! ≠ ls[p]!)

/-- `nextSame[p]` is the next occurrence of the literal at `p`. -/
def NSpec (ls nextSame : Array Nat) (n : Nat) : Prop :=
  ∀ p, p < n → p < nextSame[p]! ∧ nextSame[p]! ≤ n ∧
    (nextSame[p]! < n → ls[nextSame[p]!]! = ls[p]!) ∧
    ∀ q, p < q → q < nextSame[p]! → ls[q]! ≠ ls[p]!

/-- `head[l]` is the first occurrence of `l`. -/
def HSpec (ls head : Array Nat) (n L : Nat) : Prop :=
  head.size = L ∧ ∀ l, l < L → head[l]! ≤ n ∧ (head[l]! < n → ls[head[l]!]! = l) ∧
    ∀ q, q < head[l]! → ls[q]! ≠ l

private theorem chainsLoop_spec (ls : Array Nat) (n L : Nat) (hL : ∀ k : Nat, ls[k]! < L)
    (k : Nat) (head nextSame : Array Nat) (hk : k ≤ n) (hinv : ChInv ls n L k head nextSame) :
    ChInv ls n L n (normChainsLoop ls n k head nextSame).1
      (normChainsLoop ls n k head nextSame).2 := by
  rw [normChainsLoop]
  by_cases hkn : k < n
  · rw [dite_eq_left hkn]
    dsimp only
    apply chainsLoop_spec ls n L hL (k + 1) _ _ (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hlL := hL (n - 1 - k)
    obtain ⟨g1, g2, g3, g4⟩ := h3 _ hlL
    refine ⟨by simp [h1], by simp [h2], ?_, ?_⟩
    · intro l hl
      rw [natArr_getElem!_set!]
      split
      · rename_i he
        obtain ⟨rfl, -⟩ := he
        refine ⟨by omega, by omega, fun _ => rfl, fun q hq1 hq2 => by omega⟩
      · rename_i he
        have hne : ls[n - 1 - k]! ≠ l := fun e => he ⟨e, by omega⟩
        obtain ⟨f1, f2, f3, f4⟩ := h3 l hl
        refine ⟨by omega, f2, f3, fun q hq1 hq2 => ?_⟩
        by_cases hq : q = n - 1 - k
        · subst hq; exact hne
        · exact f4 q (by omega) hq2
    · intro p hp1 hp2
      rw [natArr_getElem!_set!]
      split
      · rename_i he
        obtain ⟨rfl, -⟩ := he
        refine ⟨by omega, g2, g3, fun q hq1 hq2 => g4 q (by omega) hq2⟩
      · rename_i he
        have hne : n - 1 - k ≠ p := fun e => he ⟨e, by omega⟩
        exact h4 p (by omega) hp2
  · rw [dite_eq_right hkn]
    have : k = n := by omega
    subst this
    exact hinv
termination_by n - k

theorem chains_spec (ls : Array Nat) (n L : Nat) (hL : ∀ k : Nat, ls[k]! < L) :
    HSpec ls (normChains ls n L).1 n L ∧ NSpec ls (normChains ls n L).2 n := by
  have H := chainsLoop_spec ls n L hL 0 (Array.replicate L n) (Array.replicate n n)
    (Nat.zero_le _)
    (by
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro l hl
        simp only [natArr_getElem!_replicate, hl, ite_true]
        refine ⟨by omega, Nat.le_refl _, by omega, fun q h1 h2 => by omega⟩
      · intro p h1 h2; omega)
  obtain ⟨h1, -, h3, h4⟩ := H
  refine ⟨⟨h1, fun l hl => ?_⟩, fun p hp => h4 p (by omega) hp⟩
  obtain ⟨-, f2, f3, f4⟩ := h3 l hl
  exact ⟨f2, f3, fun q hq => f4 q (by omega) hq⟩

/-! ### Phase B -/

theorem walk_spec (ls cs nextSame : Array Nat) (n i comp : Nat)
    (hns : ∀ p, p < n → p < nextSame[p]!) (hNS : NSpec ls nextSame n) (j : Nat) :
    j ≤ n → (j < n → ls[j]! = comp) → (∀ q, q < j → ls[q]! = comp → q < i ∨ cs[q]! = 0) →
    normChainWalk cs nextSame n i hns j ≤ n ∧
    (normChainWalk cs nextSame n i hns j < n →
      ls[normChainWalk cs nextSame n i hns j]! = comp ∧ i ≤ normChainWalk cs nextSame n i hns j ∧
        cs[normChainWalk cs nextSame n i hns j]! ≠ 0) ∧
    ∀ q, q < normChainWalk cs nextSame n i hns j → ls[q]! = comp → q < i ∨ cs[q]! = 0 := by
  induction j using normChainWalk.induct cs nextSame n i hns with
  | case1 j h ih =>
    intro hjn hjc hq
    rw [normChainWalk, dite_eq_left h]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨f1, f2, f3, f4⟩ := hNS j h.1
    have hc := hjc h.1
    apply ih f2 (fun hn => by rw [f3 hn, hc])
    intro q hq1 hq2
    by_cases hqj : q < j
    · exact hq q hqj hq2
    · by_cases hqe : q = j
      · subst hqe; exact h.2
      · exact absurd (hc ▸ hq2) (f4 q (by omega) hq1)
  | case2 j h =>
    intro hjn hjc hq
    rw [normChainWalk, dite_eq_right h]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, not_and,
      not_or] at h
    refine ⟨hjn, fun hj => ⟨hjc hj, ?_, (h hj).2⟩, hq⟩
    have := (h hj).1; omega

theorem xor_one_le (c : Nat) : c ^^^ 1 ≤ c + 1 := by
  have h1 : (c ^^^ 1) / 2 = c / 2 := by rw [Nat.xor_div_two]; simp
  have _ : (c ^^^ 1) % 2 < 2 := Nat.mod_lt _ (by omega)
  have _ := Nat.div_add_mod (c ^^^ 1) 2
  have _ := Nat.div_add_mod c 2
  omega

theorem xor_one_ne (c : Nat) : c ^^^ 1 ≠ c := by
  intro h
  have h2 : (c ^^^ 1) % 2 = 1 ↔ ¬((c % 2 = 1) ↔ (1 % 2 = 1)) := Nat.xor_mod_two_eq_one
  rw [h] at h2
  by_cases hc : c % 2 = 1 <;> simp_all

theorem cs2_le (cs : Array Nat) (i j a b : Nat) (q : Nat) (ha : a ≤ cs[i]!) (hb : b ≤ cs[j]!) :
    ((cs.set! i a).set! j b)[q]! ≤ cs[q]! := by
  rw [natArr_getElem!_set!, natArr_getElem!_set!]
  split
  · rename_i h; obtain ⟨rfl, -⟩ := h; exact hb
  · split
    · rename_i h; obtain ⟨rfl, -⟩ := h; exact ha
    · exact Nat.le_refl _

/-- One cancellation of phase B preserves `R` (the verified loop would cancel
the same pair, after dropping the zero terms). -/
theorem cancel_R (cs ls : Array Nat) (n i j deg : Nat) (hcs : cs.size = n)
    (hij : i < j) (hjn : j < n) (ha : cs[i]! ≠ 0) (hb : cs[j]! ≠ 0)
    (hlj : ls[j]! = ls[i]! ^^^ 1)
    (hfirst : ∀ q, i < q → q < j → cs[q]! ≠ 0 → ls[q]! ≠ ls[i]! ^^^ 1)
    (hII : ∀ p q, p < i → p < q → q < n → cs[p]! ≠ 0 → cs[q]! ≠ 0 → ls[q]! ≠ ls[p]! ^^^ 1)
    (hle : min cs[i]! cs[j]! ≤ deg) :
    R (decA ((cs.set! i (cs[i]! - min cs[i]! cs[j]!)).set! j (cs[j]! - min cs[i]! cs[j]!)) ls)
      (deg - min cs[i]! cs[j]!) = R (decA cs ls) deg := by
  have hTlen : (decA cs ls).length = n := by simp [hcs]
  have hTi : (decA cs ls)[i]'(by omega) = (cs[i]!, litOfCode ls[i]!) := by simp
  have hTj : (decA cs ls)[j]'(by omega) = (cs[j]!, litOfCode ls[j]!) := by simp
  have hlvi : lv ((decA cs ls)[i]'(by omega)) = true := by rw [hTi]; simpa [lv] using ha
  have hlvj : lv ((decA cs ls)[j]'(by omega)) = true := by rw [hTj]; simpa [lv] using hb
  have hlvT : ∀ P (hP : P < (decA cs ls).length), lv (decA cs ls)[P] = true → cs[P]! ≠ 0 := by
    intro P hP h; simpa [lv] using h
  have hlitT : ∀ P (hP : P < (decA cs ls).length), ((decA cs ls)[P]).2 = litOfCode ls[P]! := by
    intro P hP; simp
  obtain ⟨hri, hUi⟩ := rank_getElem (decA cs ls) i (by omega) hlvi
  obtain ⟨hrj, hUj⟩ := rank_getElem (decA cs ls) j (by omega) hlvj
  have hrij := rank_lt (decA cs ls) i j (by omega) hij hlvi
  have hU := filter_live_all (decA cs ls)
  have hz : PBCatcher.findZeroIdx ((decA cs ls).filter lv) = none := by
    rw [findZeroIdx_none_iff]
    intro t ht; simpa [lv] using hU t ht
  have hfvc : PBCatcher.findValidCompPairIdx ((decA cs ls).filter lv) deg =
      some (rank (decA cs ls) i, rank (decA cs ls) j) := by
    apply fvc_go_some _ deg _ _ hrij hrj ?_ ?_ ?_ ?_ _ 0 rfl (Nat.zero_le _)
    · rw [hUi, hUj, hTi, hTj]; simp only; rw [hlj, litOfCode_xor]
    · rw [hUi, hUj, hTi, hTj]; exact hle
    · intro r hr h1 h2
      obtain ⟨P, hP, hlP, rfl⟩ := exists_rank (decA cs ls) r hr
      have hPi : i < P := by
        apply Classical.byContradiction; intro hc
        have := rank_mono (decA cs ls) P i (by omega); omega
      have hPj : P < j := by
        apply Classical.byContradiction; intro hc
        have := rank_mono (decA cs ls) j P (by omega); omega
      rw [(rank_getElem (decA cs ls) P hP hlP).2, hUi, hTi, hlitT]
      simp only
      rw [← litOfCode_xor]
      intro e
      exact hfirst P hPi hPj (hlvT P hP hlP) (litOfCode_inj e)
    · intro p hp r hr h1 h2
      obtain ⟨P, hP, hlP, rfl⟩ := exists_rank (decA cs ls) p hp
      obtain ⟨Q, hQ, hlQ, rfl⟩ := exists_rank (decA cs ls) r hr
      have hPi : P < i := by
        apply Classical.byContradiction; intro hc
        have := rank_mono (decA cs ls) i P (by omega); omega
      have hPQ : P < Q := by
        apply Classical.byContradiction; intro hc
        have := rank_mono (decA cs ls) Q P (by omega); omega
      rw [(rank_getElem (decA cs ls) P hP hlP).2, (rank_getElem (decA cs ls) Q hQ hlQ).2,
        hlitT, hlitT, ← litOfCode_xor]
      intro e
      exact hII P Q hPi hPQ (by omega) (hlvT P hP hlP) (hlvT Q hQ hlQ) (litOfCode_inj e)
  obtain ⟨_, _, _, _, _, hR⟩ := R_cancel_step _ deg _ _ hz hfvc
  rw [R_filter' (decA cs ls), hR]
  simp only [hUi, hUj, hTi, hTj]
  rw [R_filter' (decA _ ls), R_filter' (List.set _ _ _),
    ← filter_set_set (decA cs ls) i j hij (by omega) hlvi hlvj]
  congr 2
  rw [decA_set _ _ _ _ (by simp; omega), decA_set _ _ _ _ (by omega)]

/-- Invariant of phase B at position `i`: the chain heads skip only positions
before `i` or dead ones, and no live position before `i` has a live
complement after it. -/
def BInv (ls : Array Nat) (n L : Nat) (cs head : Array Nat) (i : Nat) : Prop :=
  i ≤ n ∧ head.size = L ∧
  (∀ l, l < L → head[l]! ≤ n ∧ (head[l]! < n → ls[head[l]!]! = l) ∧
    ∀ q, q < head[l]! → ls[q]! = l → q < i ∨ cs[q]! = 0) ∧
  (∀ p q, p < i → p < q → q < n → cs[p]! ≠ 0 → cs[q]! ≠ 0 → ls[q]! ≠ ls[p]! ^^^ 1)

/-- Outcome of phase B started from `cs0`, `deg0`. -/
def BOut (ls : Array Nat) (n : Nat) (cs0 : Array Nat) (deg0 : Nat) (r : Array Nat × Nat × Bool) :
    Prop :=
  r.1.size = n ∧ R (decA r.1 ls) r.2.1 = R (decA cs0 ls) deg0 ∧
  (r.2.2 = false → ∀ p q, p < q → q < n → r.1[p]! ≠ 0 → r.1[q]! ≠ 0 → ls[q]! ≠ ls[p]! ^^^ 1)

theorem phaseB_spec (ls nextSame : Array Nat) (n L : Nat) (hns : ∀ p, p < n → p < nextSame[p]!)
    (hNS : NSpec ls nextSame n) (hcomp : ∀ k, k < n → ls[k]! ^^^ 1 < L) :
    ∀ (m : Nat) (cs head : Array Nat) (deg i : Nat) (hcs : cs.size = n),
      cs.toList.sum + (n - i) = m → BInv ls n L cs head i →
      BOut ls n cs deg (normPhaseB ls nextSame n hns cs head deg i hcs) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro cs head deg i hcs hm hI
    obtain ⟨hin, hhs, hH, hII⟩ := hI
    rw [normPhaseB]
    dsimp only
    split
    · rename_i hi
      split
      · -- dead position
        rename_i ha
        have ha' : cs[i]! = 0 := by simpa using ha
        apply ih (cs.toList.sum + (n - (i + 1))) (by omega) cs head deg (i + 1) hcs rfl
        refine ⟨by omega, hhs, fun l hl => ?_, ?_⟩
        · obtain ⟨f1, f2, f3⟩ := hH l hl
          exact ⟨f1, f2, fun q hq1 hq2 => by
            rcases f3 q hq1 hq2 with h | h
            · exact Or.inl (by omega)
            · exact Or.inr h⟩
        · intro p q hp hpq hq hcp hcq
          by_cases hpi : p = i
          · subst hpi; exact absurd ha' hcp
          · exact hII p q (by omega) hpq hq hcp hcq
      · rename_i ha
        have ha' : cs[i]! ≠ 0 := by simpa using ha
        have hcL := hcomp i hi
        obtain ⟨f1, f2, f3⟩ := hH _ hcL
        obtain ⟨w1, w2, w3⟩ := walk_spec ls cs nextSame n i (ls[i]! ^^^ 1) hns hNS
          head[ls[i]! ^^^ 1]! f1 f2 f3
        have hhead : ∀ l, l < L → (head.set! (ls[i]! ^^^ 1)
            (normChainWalk cs nextSame n i hns head[ls[i]! ^^^ 1]!))[l]! =
            if l = ls[i]! ^^^ 1 then normChainWalk cs nextSame n i hns head[ls[i]! ^^^ 1]!
            else head[l]! := by
          intro l hl
          rw [natArr_getElem!_set!]
          by_cases he : l = ls[i]! ^^^ 1
          · subst he; simp [hhs, hcL]
          · simp [he, Ne.symm he]
        split
        · -- no live complement after i
          rename_i hj
          have hjn : normChainWalk cs nextSame n i hns head[ls[i]! ^^^ 1]! = n := by omega
          apply ih (cs.toList.sum + (n - (i + 1))) (by omega) cs _ deg (i + 1) hcs rfl
          refine ⟨by omega, by simp [hhs], fun l hl => ?_, ?_⟩
          · rw [hhead l hl]
            split
            · rename_i he
              subst he
              refine ⟨w1, fun h => by omega, fun q hq1 hq2 => ?_⟩
              rcases w3 q hq1 hq2 with h | h
              · exact Or.inl (by omega)
              · exact Or.inr h
            · obtain ⟨g1, g2, g3⟩ := hH l hl
              exact ⟨g1, g2, fun q hq1 hq2 => by
                rcases g3 q hq1 hq2 with h | h
                · exact Or.inl (by omega)
                · exact Or.inr h⟩
          · intro p q hp hpq hq hcp hcq
            by_cases hpi : p = i
            · subst hpi
              intro e
              rcases w3 q (by omega) e with h | h
              · omega
              · exact hcq h
            · exact hII p q (by omega) hpq hq hcp hcq
        · rename_i hj
          have hjn : normChainWalk cs nextSame n i hns head[ls[i]! ^^^ 1]! < n := by omega
          obtain ⟨v1, v2, v3⟩ := w2 hjn
          have hij : i < normChainWalk cs nextSame n i hns head[ls[i]! ^^^ 1]! := by
            rcases Nat.lt_or_eq_of_le v2 with h | h
            · exact h
            · exfalso
              rw [← h] at v1
              exact xor_one_ne _ v1.symm
          split
          · -- cancellation
            rename_i hle
            have key : ∀ (J : Nat), i < J → J < n → ls[J]! = ls[i]! ^^^ 1 → cs[J]! ≠ 0 →
                (∀ q, q < J → ls[q]! = ls[i]! ^^^ 1 → q < i ∨ cs[q]! = 0) →
                (∀ l, l < L → (head.set! (ls[i]! ^^^ 1) J)[l]! =
                  if l = ls[i]! ^^^ 1 then J else head[l]!) →
                min cs[i]! cs[J]! ≤ deg →
                ∀ hcs2, BOut ls n cs deg (normPhaseB ls nextSame n hns
                  ((cs.set! i (cs[i]! - min cs[i]! cs[J]!)).set! J (cs[J]! - min cs[i]! cs[J]!))
                  (head.set! (ls[i]! ^^^ 1) J) (deg - min cs[i]! cs[J]!) i hcs2) := by
              intro J hij hjn v1 v3 w3 hhead hle' hcs2
              have hsum := normCancel_sum_lt cs i J (by omega) (by omega) ha' v3
              have hR := cancel_R cs ls n i J deg hcs hij hjn ha' v3 v1
                (fun q hq1 hq2 hcq e => by
                  rcases w3 q hq2 e with h | h
                  · omega
                  · exact hcq h)
                hII hle'
              have hdead : ∀ q : Nat, cs[q]! = 0 →
                  ((cs.set! i (cs[i]! - min cs[i]! cs[J]!)).set! J
                    (cs[J]! - min cs[i]! cs[J]!))[q]! = 0 := by
                intro q hq
                have := cs2_le cs i J (cs[i]! - min cs[i]! cs[J]!) (cs[J]! - min cs[i]! cs[J]!) q
                  (by omega) (by omega)
                omega
              have hrec := ih _ (by omega)
                ((cs.set! i (cs[i]! - min cs[i]! cs[J]!)).set! J (cs[J]! - min cs[i]! cs[J]!))
                (head.set! (ls[i]! ^^^ 1) J) (deg - min cs[i]! cs[J]!) i hcs2 rfl
                ⟨hin, by simp [hhs], fun l hl => by
                  rw [hhead l hl]
                  split
                  · rename_i he
                    subst he
                    refine ⟨Nat.le_of_lt hjn, fun _ => v1, fun q hq1 hq2 => ?_⟩
                    rcases w3 q hq1 hq2 with h | h
                    · exact Or.inl h
                    · exact Or.inr (hdead q h)
                  · obtain ⟨g1, g2, g3⟩ := hH l hl
                    exact ⟨g1, g2, fun q hq1 hq2 => by
                      rcases g3 q hq1 hq2 with h | h
                      · exact Or.inl h
                      · exact Or.inr (hdead q h)⟩,
                 fun p q hp hpq hq hcp hcq =>
                  hII p q hp hpq hq (fun h => hcp (hdead p h)) (fun h => hcq (hdead q h))⟩
              obtain ⟨r1, r2, r3⟩ := hrec
              exact ⟨r1, r2.trans hR, r3⟩
            exact key _ hij hjn v1 v3 w3 hhead hle _
          · -- blocked
            exact ⟨hcs, rfl, fun h => absurd h (by simp)⟩
    · rename_i hi
      refine ⟨hcs, rfl, fun _ p q hpq hq hcp hcq => hII p q (by omega) hpq hq hcp hcq⟩

/-! ### Assembly -/

theorem noComp_of_II (cs ls : Array Nat) (n : Nat) (hcs : cs.size = n)
    (hII : ∀ p q, p < q → q < n → cs[p]! ≠ 0 → cs[q]! ≠ 0 → ls[q]! ≠ ls[p]! ^^^ 1) :
    NoComp ((decA cs ls).filter lv) := by
  unfold NoComp
  rw [List.pairwise_iff_getElem]
  intro p r hp hr hpr
  simp only [List.length_map] at hp hr
  simp only [List.getElem_map]
  obtain ⟨P, hP, hlP, rfl⟩ := exists_rank (decA cs ls) p hp
  obtain ⟨Q, hQ, hlQ, rfl⟩ := exists_rank (decA cs ls) r hr
  have hPQ : P < Q := by
    apply Classical.byContradiction; intro hc
    have := rank_mono (decA cs ls) Q P (by omega); omega
  rw [(rank_getElem (decA cs ls) P hP hlP).2, (rank_getElem (decA cs ls) Q hQ hlQ).2]
  simp only [decA_getElem]
  rw [← litOfCode_xor]
  intro e
  simp only [decA_length] at hP hQ
  have hcp : cs[P]! ≠ 0 := by simpa [lv] using hlP
  have hcq : cs[Q]! ≠ 0 := by simpa [lv] using hlQ
  exact hII P Q hPQ (by omega) hcp hcq (litOfCode_inj e)

/-- The 4-tuple result of `normalizeArraysCore` encodes `R` of the input. -/
def Enc4 (r : Array Nat × Array Nat × Nat × Bool) (C : Sat.PB.Constr) : Prop :=
  r.1.size = r.2.1.size ∧ decA r.1 r.2.1 = C.terms ∧ r.2.2.1 = C.degree

/-- `normDense` (phases B and C, or the general fallback after a blocked
cancellation) encodes `R` of its input, when every literal code and its
complement are below `L`. -/
theorem normDense_eq (cs ls : Array Nat) (deg L : Nat) (hL : ∀ k : Nat, ls[k]! < L)
    (hL1 : ∀ k : Nat, ls[k]! + 1 < L) (hs : cs.size = ls.size) :
    Enc4 (normDense cs ls deg L hL) (R (decA cs ls) deg) := by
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
  obtain ⟨o1, o2, o3⟩ := hout
  split
  · obtain ⟨g1, g2, g3⟩ := normalizeArraysGeneral_eq
      (normPhaseB ls (normChains ls cs.size L).2 cs.size
        (normChains_next ls cs.size L hL) cs
        (normChains ls cs.size L).1 deg 0 rfl).1 ls
      (normPhaseB ls (normChains ls cs.size L).2 cs.size
        (normChains_next ls cs.size L hL) cs
        (normChains ls cs.size L).1 deg 0 rfl).2.1 (by omega)
    rw [o2] at g2 g3
    exact ⟨g1, g2, g3⟩
  · rename_i hnb
    have hnb' : (normPhaseB ls (normChains ls cs.size L).2 cs.size
        (normChains_next ls cs.size L hL) cs
        (normChains ls cs.size L).1 deg 0 rfl).2.2 = false := by simpa using hnb
    obtain ⟨c1, c2⟩ := phaseC_spec
      (normPhaseB ls (normChains ls cs.size L).2 cs.size
        (normChains_next ls cs.size L hL) cs
        (normChains ls cs.size L).1 deg 0 rfl).1 ls cs.size L o1 hL
    rw [← o2, R_filter',
      R_merge_all _ _ _ rfl (filter_live_all _) (noComp_of_II _ ls cs.size o1 (o3 hnb'))]
    exact ⟨c1, c2, rfl⟩

/-! ### Renaming variables

The verified loop compares literals only for equality and complementarity,
so it commutes with a renaming of the variables that is injective on the
variables that occur (`R_ren`). This justifies running the array normalizer
on densely renamed literal codes (`denseRename`) and mapping the result back. -/

/-- Rename the variable of a literal. -/
def litRen (h : Nat → Nat) : Sat.PB.Literal → Sat.PB.Literal
  | .pos v => .pos (h v)
  | .neg v => .neg (h v)

/-- Rename the variable of a term. -/
def termRen (h : Nat → Nat) (t : Term) : Term := (t.1, litRen h t.2)

theorem litRen_negate (h : Nat → Nat) (l : Sat.PB.Literal) :
    litRen h l.negate = (litRen h l).negate := by
  cases l <;> rfl

theorem negate_var (l : Sat.PB.Literal) : l.negate.var = l.var := by
  cases l <;> rfl

theorem litRen_eq_iff (h : Nat → Nat) {a b : Sat.PB.Literal}
    (hi : h a.var = h b.var → a.var = b.var) : litRen h a = litRen h b ↔ a = b := by
  constructor
  · intro e
    cases a <;> cases b <;>
      simp only [litRen, Sat.PB.Literal.var, Sat.PB.Literal.pos.injEq, Sat.PB.Literal.neg.injEq,
        reduceCtorEq] at e hi ⊢
    · exact hi e
    · exact hi e
  · rintro rfl; rfl

theorem litRen_beq (h : Nat → Nat) {a b : Sat.PB.Literal}
    (hi : h a.var = h b.var → a.var = b.var) : (litRen h a == litRen h b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact litRen_eq_iff h hi

/-- The variables of `T` satisfy `P`. -/
def VarsIn (P : Nat → Prop) (T : List Term) : Prop := ∀ a ∈ T, P a.2.var

theorem findZeroIdx_ren (h : Nat → Nat) (T : List Term) :
    PBCatcher.findZeroIdx (T.map (termRen h)) = PBCatcher.findZeroIdx T := by
  unfold PBCatcher.findZeroIdx
  rw [List.findIdx?_map]
  rfl

theorem getElem!_map_ren_fst (h : Nat → Nat) (T : List Term) (j : Nat) :
    ((T.map (termRen h))[j]!).1 = (T[j]!).1 := by
  by_cases hj : j < T.length
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos T j hj]
    simp [termRen]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg T j hj]

theorem VarsIn_eraseIdx (P : Nat → Prop) (T : List Term) (k : Nat) (hT : VarsIn P T) :
    VarsIn P (T.eraseIdx k) := fun a ha => hT a (List.mem_of_mem_eraseIdx ha)

theorem VarsIn_set (P : Nat → Prop) (T : List Term) (k : Nat) (x : Term) (hT : VarsIn P T)
    (hx : P x.2.var) : VarsIn P (T.set k x) := fun a ha => by
  rcases List.mem_or_eq_of_mem_set ha with h' | h'
  · exact hT a h'
  · rw [h']; exact hx

section Ren
variable (h : Nat → Nat) (P : Nat → Prop) (Hinj : ∀ v w, P v → P w → h v = h w → v = w)
include Hinj

theorem fvc_go_ren (T : List Term) (d : Nat) :
    ∀ (rest : List Term) (i : Nat), VarsIn P rest →
      PBCatcher.findValidCompPairIdx.go (T.map (termRen h)) d i (rest.map (termRen h)) =
        PBCatcher.findValidCompPairIdx.go T d i rest
  | [], _, _ => rfl
  | (a, l) :: rest, i, hP => by
    have hl : P l.var := hP (a, l) (by simp)
    have hrest : VarsIn P rest := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, termRen, PBCatcher.findValidCompPairIdx.go]
    have hf : (rest.map (termRen h)).findIdx? (fun x => x.2 == (litRen h l).negate) =
        rest.findIdx? (fun x => x.2 == l.negate) := by
      rw [List.findIdx?_map]
      apply findIdx?_congr _ _ _ _ rfl
      intro k h1 _
      simp only [Function.comp, termRen]
      rw [← litRen_negate]
      apply litRen_beq h
      intro e
      rw [negate_var] at e ⊢
      exact Hinj _ _ (hrest _ (List.getElem_mem h1)) hl e
    show (match (rest.map (termRen h)).findIdx? (fun x => x.2 == (litRen h l).negate) with
      | some offset =>
        match (T.map (termRen h))[i + 1 + offset]! with
        | (b, _) => if min a b ≤ d then some (i, i + 1 + offset)
          else PBCatcher.findValidCompPairIdx.go (T.map (termRen h)) d (i + 1)
            (rest.map (termRen h))
      | none => PBCatcher.findValidCompPairIdx.go (T.map (termRen h)) d (i + 1)
          (rest.map (termRen h))) =
      (match rest.findIdx? (fun x => x.2 == l.negate) with
      | some offset =>
        match T[i + 1 + offset]! with
        | (b, _) => if min a b ≤ d then some (i, i + 1 + offset)
          else PBCatcher.findValidCompPairIdx.go T d (i + 1) rest
      | none => PBCatcher.findValidCompPairIdx.go T d (i + 1) rest)
    rw [hf, fvc_go_ren T d rest (i + 1) hrest]
    cases rest.findIdx? (fun x => x.2 == l.negate) with
    | none => rfl
    | some off =>
      have e : ((T.map (termRen h))[i + 1 + off]!).fst = (T[i + 1 + off]!).fst :=
        getElem!_map_ren_fst h T (i + 1 + off)
      simp only [e]

theorem flt_go_ren :
    ∀ (rest : List Term) (i : Nat), VarsIn P rest →
      PBCatcher.findLikeTermIdx.go i (rest.map (termRen h)) =
        PBCatcher.findLikeTermIdx.go i rest
  | [], _, _ => rfl
  | (a, l) :: rest, i, hP => by
    have hl : P l.var := hP (a, l) (by simp)
    have hrest : VarsIn P rest := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, termRen, PBCatcher.findLikeTermIdx.go]
    have hf : (rest.map (termRen h)).findIdx? (fun x => x.2 == litRen h l) =
        rest.findIdx? (fun x => x.2 == l) := by
      rw [List.findIdx?_map]
      apply findIdx?_congr _ _ _ _ rfl
      intro k h1 _
      simp only [Function.comp, termRen]
      apply litRen_beq h
      intro e
      exact Hinj _ _ (hrest _ (List.getElem_mem h1)) hl e
    show (match (rest.map (termRen h)).findIdx? (fun x => x.2 == litRen h l) with
      | some offset => some (i, i + 1 + offset)
      | none => PBCatcher.findLikeTermIdx.go (i + 1) (rest.map (termRen h))) =
      (match rest.findIdx? (fun x => x.2 == l) with
      | some offset => some (i, i + 1 + offset)
      | none => PBCatcher.findLikeTermIdx.go (i + 1) rest)
    rw [hf, flt_go_ren rest (i + 1) hrest]

/-- **Equivariance.** The verified loop commutes with a renaming of the
variables that is injective on the variables that occur. -/
theorem R_ren : ∀ (m : Nat) (T : List Term) (d : Nat), pot T = m → VarsIn P T →
    R (T.map (termRen h)) d = ⟨(R T d).terms.map (termRen h), (R T d).degree⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro T d hm hT
    cases hz : PBCatcher.findZeroIdx T with
    | some idx =>
      have hz' : PBCatcher.findZeroIdx (T.map (termRen h)) = some idx := by
        rw [findZeroIdx_ren]; exact hz
      have hp := pot_zero_step T idx hz
      rw [← List.eraseIdx_eq_take_drop_succ] at hp
      rw [R_zero_step _ d idx hz', R_zero_step _ d idx hz, ← map_eraseIdx']
      exact ih _ (by omega) _ d rfl (VarsIn_eraseIdx P T idx hT)
    | none =>
      have hz' : PBCatcher.findZeroIdx (T.map (termRen h)) = none := by
        rw [findZeroIdx_ren]; exact hz
      have hfvc : PBCatcher.findValidCompPairIdx (T.map (termRen h)) d =
          PBCatcher.findValidCompPairIdx T d :=
        fvc_go_ren h P Hinj T d T 0 hT
      have hflt : PBCatcher.findLikeTermIdx (T.map (termRen h)) =
          PBCatcher.findLikeTermIdx T :=
        flt_go_ren h P Hinj T 0 hT
      cases hc : PBCatcher.findValidCompPairIdx T d with
      | some pq =>
        obtain ⟨i, j⟩ := pq
        obtain ⟨hi, hj, hij, _, _, hR⟩ := R_cancel_step T d i j hz hc
        obtain ⟨hi', hj', _, _, _, hR'⟩ := R_cancel_step (T.map (termRen h)) d i j hz'
          (hfvc.trans hc)
        have hp := pot_cancel_step T i j hi hj hij hz
          (T[i].1 - min T[i].1 T[j].1, T[i].2) (T[j].1 - min T[i].1 T[j].1, T[j].2)
          (by simp only; omega)
        rw [take_set_drop_set T i j _ _ hij hj] at hp
        rw [hR', hR]
        simp only [List.getElem_map, termRen]
        have e : ((T.map (termRen h)).set i (T[i].1 - min T[i].1 T[j].1, litRen h T[i].2)).set j
            (T[j].1 - min T[i].1 T[j].1, litRen h T[j].2) =
            ((T.set i (T[i].1 - min T[i].1 T[j].1, T[i].2)).set j
              (T[j].1 - min T[i].1 T[j].1, T[j].2)).map (termRen h) := by
          simp only [List.map_set, termRen]
        rw [e]
        exact ih _ (by omega) _ _ rfl
          (VarsIn_set P _ _ _ (VarsIn_set P _ _ _ hT (hT T[i] (List.getElem_mem hi)))
            (hT T[j] (List.getElem_mem hj)))
      | none =>
        cases hl : PBCatcher.findLikeTermIdx T with
        | some pq =>
          obtain ⟨i, j⟩ := pq
          obtain ⟨hi, hj, hij, _, hR⟩ := R_merge_step T d i j hz hc hl
          obtain ⟨hi', hj', _, _, hR'⟩ := R_merge_step (T.map (termRen h)) d i j hz'
            (hfvc.trans hc) (hflt.trans hl)
          have hp := pot_merge_step T i j hi hj hij (T[i].1 + T[j].1, T[i].2)
          rw [take_set_drop_erase T i j _ hij hj] at hp
          rw [hR', hR]
          simp only [List.getElem_map, termRen]
          have e : ((T.map (termRen h)).set i (T[i].1 + T[j].1, litRen h T[i].2)).eraseIdx j =
              ((T.set i (T[i].1 + T[j].1, T[i].2)).eraseIdx j).map (termRen h) := by
            rw [map_eraseIdx']
            simp only [List.map_set, termRen]
          rw [e]
          exact ih _ (by omega) _ _ rfl
            (VarsIn_eraseIdx P _ _ (VarsIn_set P _ _ _ hT (hT T[i] (List.getElem_mem hi))))
        | none =>
          rw [R_fix _ d hz' (hfvc.trans hc) (hflt.trans hl), R_fix _ d hz hc hl]

end Ren

/-- The variables of the output of the verified loop occur in its input. -/
theorem R_vars (P : Nat → Prop) : ∀ (m : Nat) (T : List Term) (d : Nat), pot T = m →
    VarsIn P T → VarsIn P (R T d).terms := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro T d hm hT
    cases hz : PBCatcher.findZeroIdx T with
    | some idx =>
      have hp := pot_zero_step T idx hz
      rw [← List.eraseIdx_eq_take_drop_succ] at hp
      rw [R_zero_step _ d idx hz]
      exact ih _ (by omega) _ d rfl (fun a ha => hT a (List.mem_of_mem_eraseIdx ha))
    | none =>
      cases hc : PBCatcher.findValidCompPairIdx T d with
      | some pq =>
        obtain ⟨i, j⟩ := pq
        obtain ⟨hi, hj, hij, _, _, hR⟩ := R_cancel_step T d i j hz hc
        have hp := pot_cancel_step T i j hi hj hij hz
          (T[i].1 - min T[i].1 T[j].1, T[i].2) (T[j].1 - min T[i].1 T[j].1, T[j].2)
          (by simp only; omega)
        rw [take_set_drop_set T i j _ _ hij hj] at hp
        rw [hR]
        apply ih _ (by omega) _ _ rfl
        intro a ha
        rcases List.mem_or_eq_of_mem_set ha with h1 | h1
        · rcases List.mem_or_eq_of_mem_set h1 with h2 | h2
          · exact hT a h2
          · rw [h2]; exact hT T[i] (List.getElem_mem hi)
        · rw [h1]; exact hT T[j] (List.getElem_mem hj)
      | none =>
        cases hl : PBCatcher.findLikeTermIdx T with
        | some pq =>
          obtain ⟨i, j⟩ := pq
          obtain ⟨hi, hj, hij, _, hR⟩ := R_merge_step T d i j hz hc hl
          have hp := pot_merge_step T i j hi hj hij (T[i].1 + T[j].1, T[i].2)
          rw [take_set_drop_erase T i j _ hij hj] at hp
          rw [hR]
          apply ih _ (by omega) _ _ rfl
          intro a ha
          rcases List.mem_or_eq_of_mem_set (List.mem_of_mem_eraseIdx ha) with h1 | h1
          · exact hT a h1
          · rw [h1]; exact hT T[i] (List.getElem_mem hi)
        | none =>
          rw [R_fix _ d hz hc hl]; exact hT

/-! ### Dense renaming of literal codes -/

theorem renCode_div (inv : Array Nat) (d : Nat) : renCode inv d / 2 = inv[d / 2]! := by
  unfold renCode; omega

theorem renCode_mod (inv : Array Nat) (d : Nat) : renCode inv d % 2 = d % 2 := by
  unfold renCode; omega

theorem litOfCode_var (d : Nat) : (litOfCode d).var = d / 2 := by
  unfold litOfCode; split <;> rfl

theorem litOfCode_renCode (inv : Array Nat) (d : Nat) :
    litOfCode (renCode inv d) = litRen (fun k => inv[k]!) (litOfCode d) := by
  unfold litOfCode
  rw [renCode_div, renCode_mod]
  split <;> rfl

theorem decA_mapRen (cs ds inv : Array Nat) (hs : cs.size ≤ ds.size) :
    decA cs (ds.map (renCode inv)) = (decA cs ds).map (termRen (fun k => inv[k]!)) := by
  unfold decA
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' : i < ds.size := Nat.lt_of_lt_of_le (List.mem_range.mp hi) hs
  simp only [Function.comp, termRen]
  rw [getElem!_pos (ds.map (renCode inv)) i (by simpa using hi'), getElem!_pos ds i hi',
    Array.getElem_map, litOfCode_renCode]

/-- Specification of `renCodes`: every produced code is the image of the
original code under one function of its variable and maps back to it. -/
private theorem renCodes_spec (look : Nat → Nat) (ls inv : Array Nat) (B : Nat)
    (k : Nat) (acc ds : Array Nat) (hk : k ≤ ls.size) (hacc : acc.size = k)
    (hP : ∀ p, p < k → acc[p]! = 2 * look (ls[p]! / 2) + ls[p]! % 2 ∧
      renCode inv acc[p]! = ls[p]!)
    (h : renCodes look ls inv B k acc = some ds) :
    ds.size = ls.size ∧ ∀ p, p < ls.size →
      ds[p]! = 2 * look (ls[p]! / 2) + ls[p]! % 2 ∧ renCode inv ds[p]! = ls[p]! := by
  rw [renCodes] at h
  by_cases hk' : k < ls.size
  · rw [dite_eq_left hk'] at h
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      apply renCodes_spec look ls inv B (k + 1) _ ds (by omega) (by simp [hacc]) _ h
      intro p hp
      rw [natArr_getElem!_push]
      by_cases hpk : p = k
      · subst hpk; rw [ite_eq_right (by omega), ite_eq_left hacc.symm]; exact ⟨rfl, hc.2⟩
      · rw [ite_eq_left (by omega)]; exact hP p (by omega)
    · cases h
  · rw [dite_eq_right hk'] at h
    cases h
    have : k = ls.size := by omega
    subst this
    exact ⟨hacc, hP⟩
termination_by ls.size - k

theorem denseRename_spec (ls ds inv : Array Nat) (h : denseRename ls = some (ds, inv)) :
    ds.size = ls.size ∧ (∀ p, p < ls.size → renCode inv ds[p]! = ls[p]!) ∧
    ∀ p q, p < ls.size → q < ls.size → ls[p]! / 2 = ls[q]! / 2 → ds[p]! / 2 = ds[q]! / 2 := by
  have key : ∀ (look : Nat → Nat) (inv' ds' : Array Nat),
      renCodes look ls inv' (2 * ls.size + 2) 0 (Array.mkEmpty ls.size) = some ds' →
      ds'.size = ls.size ∧ (∀ p, p < ls.size → renCode inv' ds'[p]! = ls[p]!) ∧
      ∀ p q, p < ls.size → q < ls.size → ls[p]! / 2 = ls[q]! / 2 →
        ds'[p]! / 2 = ds'[q]! / 2 := by
    intro look inv' ds' hds
    obtain ⟨h1, h2⟩ := renCodes_spec look ls _ _ 0 _ _ (Nat.zero_le _) (by simp)
      (fun p hp => absurd hp (Nat.not_lt_zero _)) hds
    refine ⟨h1, fun p hp => (h2 p hp).2, fun p q hp hq e => ?_⟩
    rw [(h2 p hp).1, (h2 q hq).1, e]
    omega
  unfold denseRename at h
  dsimp only at h
  split at h
  · split at h
    · rename_i ds' hds
      cases h
      exact key _ _ _ hds
    · cases h
  · split at h
    · rename_i ds' hds
      cases h
      exact key _ _ _ hds
    · cases h

/-- Under a dense renaming, the original term list is the renamed list with
the variables mapped back by `inv`, and `inv` is injective on the renamed
variables that occur. -/
theorem denseRename_dec (cs ls ds inv : Array Nat) (hs : cs.size = ls.size)
    (h : denseRename ls = some (ds, inv)) :
    decA cs ls = (decA cs ds).map (termRen (fun k => inv[k]!)) ∧
    (∀ v w, (∃ p, p < ls.size ∧ ds[p]! / 2 = v) → (∃ p, p < ls.size ∧ ds[p]! / 2 = w) →
      inv[v]! = inv[w]! → v = w) ∧
    VarsIn (fun v => ∃ p, p < ls.size ∧ ds[p]! / 2 = v) (decA cs ds) := by
  obtain ⟨h1, h2, h3⟩ := denseRename_spec ls ds inv h
  refine ⟨?_, ?_, ?_⟩
  · have e : ls = ds.map (renCode inv) := by
      apply Array.ext
      · simp [h1]
      · intro i hi1 hi2
        have := h2 i hi1
        rw [getElem!_pos ls i hi1, getElem!_pos ds i (by omega)] at this
        simp [this]
    rw [e, decA_mapRen _ _ _ (by omega)]
  · rintro v w ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ e
    apply h3 p q hp hq
    rw [← h2 p hp, ← h2 q hq, renCode_div, renCode_div, e]
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    simp only [decA_length] at hk
    simp only [decA_getElem, litOfCode_var]
    exact ⟨k, by omega, rfl⟩

theorem code_eq_of (a b : Nat) (h1 : a / 2 = b / 2) (h2 : a % 2 = b % 2) : a = b := by
  omega

theorem xor_one_div (b : Nat) : (b ^^^ 1) / 2 = b / 2 := by
  rw [Nat.xor_div_two]; simp

theorem xor_one_mod (b : Nat) : (b ^^^ 1) % 2 = 1 - b % 2 := by
  have h := @Nat.xor_mod_two_eq_one b 1
  have : (b ^^^ 1) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases hb : b % 2 = 1
  · have : ¬ (b ^^^ 1) % 2 = 1 := fun e => (h.mp e) (iff_of_true hb rfl)
    omega
  · have : (b ^^^ 1) % 2 = 1 := h.mpr (fun e => hb (e.mpr rfl))
    omega

theorem code_eq_xor (a b : Nat) (h1 : a / 2 = b / 2) (h2 : a % 2 ≠ b % 2) : a = b ^^^ 1 := by
  apply code_eq_of
  · rw [xor_one_div]; exact h1
  · rw [xor_one_mod]; omega

theorem renCode_xor (inv : Array Nat) (d : Nat) : renCode inv (d ^^^ 1) = renCode inv d ^^^ 1 := by
  apply code_eq_of
  · rw [renCode_div, xor_one_div, xor_one_div, renCode_div]
  · rw [renCode_mod, xor_one_mod, xor_one_mod, renCode_mod]

/-- `renCode inv` is injective on codes whose variables are in a set on
which `inv` is injective. -/
theorem renCode_inj (inv : Array Nat) (P : Nat → Prop)
    (Hinj : ∀ v w, P v → P w → inv[v]! = inv[w]! → v = w) {a b : Nat} (ha : P (a / 2))
    (hb : P (b / 2)) (h : renCode inv a = renCode inv b) : a = b := by
  apply code_eq_of
  · apply Hinj _ _ ha hb
    rw [← renCode_div, ← renCode_div, h]
  · rw [← renCode_mod inv a, ← renCode_mod inv b, h]

theorem flt_go_none (U : List Term)
    (h : ∀ p (hp : p < U.length) r (hr : r < U.length), p < r → U[r].2 ≠ U[p].2) :
    ∀ k s, U.length - s = k → PBCatcher.findLikeTermIdx.go s (U.drop s) = none := by
  intro k
  induction k with
  | zero =>
    intro s hk
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro s hk
    rw [List.drop_eq_getElem_cons (by omega)]
    rw [show U[s] = (U[s].1, U[s].2) from rfl, PBCatcher.findLikeTermIdx.go, pred_snd_eq]
    have hf : (U.drop (s + 1)).findIdx? (fun t => t.2 == U[s].2) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro t ht
      rw [List.mem_iff_getElem] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      simp only [List.getElem_drop]
      simp only [List.length_drop] at hr
      rw [beq_eq_false_iff_ne]; exact h s (by omega) (s + 1 + r) (by omega) (by omega)
    rw [hf]
    exact ih (s + 1) (by omega)

/-- On zero-free arrays whose literal codes have pairwise distinct variables
the verified normalizer is the identity. -/
theorem R_arr_distinct (cs ls : Array Nat) (d : Nat)
    (hnz : ∀ t ∈ decA cs ls, lv t = true)
    (hvar : ∀ p q, p < q → q < cs.size → ls[p]! / 2 ≠ ls[q]! / 2) :
    R (decA cs ls) d = ⟨decA cs ls, d⟩ := by
  apply R_fix
  · rw [findZeroIdx_none_iff]
    intro t ht
    have := hnz t ht
    simpa [lv] using this
  · apply fvc_none
    intro p hp r hr hpr
    simp only [decA_length, decA_getElem, ne_eq] at hp hr ⊢
    rw [← litOfCode_xor]
    intro e
    have e' := litOfCode_inj e
    apply hvar p r hpr hr
    rw [e', xor_one_div]
  · apply flt_go_none _ _ _ 0 rfl
    intro p hp r hr hpr
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      ne_eq] at hp hr ⊢
    intro e
    exact hvar p r hpr hr (by rw [litOfCode_inj e])

/-- `renIdentity ds k` means: every position from `k` on has its own number. -/
theorem renIdentity_spec (ds : Array Nat) (k : Nat) (h : renIdentity ds k = true) :
    ∀ p, k ≤ p → p < ds.size → ds[p]! / 2 = p := by
  rw [renIdentity] at h
  by_cases hk : k < ds.size
  · rw [dite_eq_left hk] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro p hp1 hp2
    by_cases e : p = k
    · subst e; exact h.1
    · exact renIdentity_spec ds (k + 1) h.2 p (by omega) hp2
  · intro p hp1 hp2; omega
termination_by ds.size - k

/-- A dense renaming that is the identity on variable numbers shows that the
variables of `ls` are pairwise distinct. -/
theorem denseRename_distinct (ls ds inv : Array Nat) (hR : denseRename ls = some (ds, inv))
    (hid : renIdentity ds 0 = true) :
    ∀ p q, p < q → q < ls.size → ls[p]! / 2 ≠ ls[q]! / 2 := by
  obtain ⟨hds, -, h3⟩ := denseRename_spec ls ds inv hR
  have hI := renIdentity_spec ds 0 hid
  intro p q hpq hq e
  have := h3 p q (by omega) hq e
  rw [hI p (Nat.zero_le _) (by omega), hI q (Nat.zero_le _) (by omega)] at this
  omega

theorem normalizeArraysCore_eq (coeffs lits : Array Nat) (deg : Nat)
    (_hs : coeffs.size = lits.size) :
    Enc4 (normalizeArraysCore coeffs lits deg) (R (decA coeffs lits) deg) := by
  obtain ⟨hA1, hA2⟩ := phaseA_spec coeffs lits
  have hmax := normPhaseA_maxLit coeffs lits
  unfold normalizeArraysCore
  split
  rename_i cs ls maxLit hA
  rw [hA] at hA1 hA2 hmax
  simp only at hA1 hA2 hmax
  rw [R_filter', ← hA2]
  dsimp only
  split
  · exact normDense_eq cs ls deg (maxLit + 2) _ (fun k => by have := hmax k; omega) hA1
  · split
    · rename_i ds inv hR
      split
      · rename_i hid
        have hnz : ∀ t ∈ decA cs ls, lv t = true := by
          rw [hA2]; exact filter_live_all _
        rw [R_arr_distinct cs ls deg hnz
          (fun p q hpq hq => denseRename_distinct ls ds inv hR hid p q hpq (by omega))]
        exact ⟨hA1, rfl, rfl⟩
      have hB := denseRename_bound ls ds inv hR
      obtain ⟨hds, -, -⟩ := denseRename_spec ls ds inv hR
      obtain ⟨e1, e2, e3⟩ := normDense_eq cs ds deg (2 * ls.size + 3) _
        (fun k => by have := hB k; omega) (by rw [hds]; exact hA1)
      obtain ⟨hdec, hinj, hvars⟩ := denseRename_dec cs ls ds inv hA1 hR
      generalize normDense cs ds deg (2 * ls.size + 3) _ = r at e1 e2 e3
      obtain ⟨outC, outD, d', b⟩ := r
      simp only at e1 e2 e3 ⊢
      rw [hdec, R_ren (fun k => inv[k]!) _ hinj _ _ deg rfl hvars]
      refine ⟨by simp [e1], ?_, e3⟩
      rw [decA_mapRen _ _ _ (Nat.le_of_eq e1), e2]
    · obtain ⟨g1, g2, g3⟩ := normalizeArraysGeneral_eq cs ls deg hA1
      exact ⟨g1, g2, g3⟩
/-- Every `normalizeConstrFast` input decodes to the original terms. -/
theorem decA_encode (c : Sat.PB.Constr) :
    decA (c.terms.toArray.map (·.1)) (c.terms.toArray.map (litCode ·.2)) = c.terms := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [decA_getElem]
    simp only [decA_length, Array.size_map, List.size_toArray] at h1
    rw [getElem!_pos _ k (by simpa using h1), getElem!_pos _ k (by simpa using h1)]
    simp [litOfCode_litCode]

/-- **Main theorem.** The runtime normalizer equals the verified one. -/
theorem normalizeConstrFast_eq (c : Sat.PB.Constr) :
    normalizeConstrFast c = normalizeConstr c := by
  rw [normalizeConstr_eq_R]
  obtain ⟨_, e2, e3⟩ := normalizeArraysCore_eq (c.terms.toArray.map (·.1))
    (c.terms.toArray.map (litCode ·.2)) c.degree (by simp)
  rw [decA_encode] at e2 e3
  unfold normalizeConstrFast normalizeArrays
  dsimp only
  rw [show R c.terms c.degree = ⟨(R c.terms c.degree).terms, (R c.terms c.degree).degree⟩
    from rfl, ← e2, ← e3]
  rfl

/-- Compiler replacement rule: compiled code runs the array normalizer
`normalizeConstrFast` wherever a definition compiled after this theorem
calls the verified normalizer `normalizeConstr`. Kernel-checked, from
`normalizeConstrFast_eq`. -/
@[csimp] theorem normalizeConstr_eq_fast :
    @normalizeConstr = @normalizeConstrFast :=
  funext fun c => (normalizeConstrFast_eq c).symm

end PBCatcher.NormRefine
