/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.Reflect
import PBCatcher.FConstrRefine

/-!
# Refinement of the index-based database goals

The fast checker answers the database goals of `red`, checked `delc` and `dom`
through two indices kept in the state (`occIdx`, `normIdx`, grown by
`FBoolCheckState.extendIdx`), instead of scanning the database. This file

* defines what the indices promise about a database (`IdxCovers`) and the
  state invariant that makes `extendIdx` establish that promise (`IdxInv`);
* proves `IdxInv` preserved by every operation that changes the database,
  the id counter or the indices, and by the whole fast step loop
  (`execFStepsFuel_spec`, `execFStepsFuel_idxInv`; initial state
  `IdxInv.fromConstrs`); `extendIdx` turns `IdxInv` into `IdxCovers`
  (`extendIdx_covers`);
* proves the index-based checks equal to their verified counterparts, as
  Boolean equalities: `inDbIdx` = `constrInDB` (`inDbIdx_eq`), `domFreshF` =
  `domFresh` (`domFreshF_eq`), `dbGoalsCoveredF` = the database-goal conjunct
  of `checkRedundance` / `checkRedOrder` (`dbGoalsCoveredF_eq`, state forms
  `dbGoalsCoveredF_red`, `dbGoalsCoveredF_delc`), `dbGoalsCoveredDomF` = the
  core-goal conjunct of `checkDominance` (`dbGoalsCoveredDomF_eq`,
  `dbGoalsCoveredDomF_dom`); the linear goal tests equal the verified ones
  (`trivialByPairF_eq`, `impliesSyntacticL_eq`, `hashGoalsCoveredF_eq`,
  `domHashCoveredF_eq`, `domOrderGoalsCoveredF_eq`, `domObjCoveredF_eq`,
  `objuGoalCoveredF_eq`).

The only assumption on the database contents is `DBInv` (every stored fast
constraint is well-formed and has a truthful block flag, `FInv`), used to
replace `normalizeFConstr` by the verified normalizer (`normalizeFConstr_eq`)
in the keys. All names live in `PBCatcher.Reflect.Fast.IndexRefine`.
-/

namespace PBCatcher.Reflect.Fast.IndexRefine

open PBCatcher PBCatcher.Reflect

/-! ### Definitions -/

/-- Key under which `indexConstr` files a fast constraint. -/
def keyF (c : FConstr) : Nat × List (Nat × Nat) :=
  hashKeyF (normalizeFConstr c)

/-- Type of the occurrence index. -/
abbrev OccIdx := Std.HashMap Nat (Array Nat)

/-- Type of the normalized-key index. -/
abbrev KeyIdx := Std.HashMap (Nat × List (Nat × Nat)) (Array Nat)

/-- `m1` is a sub-map of `m2`. -/
def SubMap (m1 m2 : Std.HashMap Nat FConstr) : Prop :=
  ∀ (id : Nat) c, m1[id]? = some c → m2[id]? = some c

/-- What the indices promise about a database `m` at the moment a check reads
them: coverage (every constraint of `m` is filed under each of its variables
and under its key) and authenticity (every filed id that is present in `m`
really has that variable, respectively that key).

Which check uses which part: the candidate enumeration of
`dbGoalsCoveredF`/`dbGoalsCoveredDomF` needs only `occ_cov` (a spurious
candidate is a live goal constraint and is checked as the verified checker
checks it); the "already in the database" test `inDbIdx` needs `key_cov`
(completeness) and `key_auth` (soundness); the aux freshness test `domFreshF`
needs `occ_cov` (soundness) and `occ_auth` (completeness). -/
structure IdxCovers (occ : OccIdx) (nidx : KeyIdx) (m : Std.HashMap Nat FConstr) : Prop where
  occ_cov : ∀ (id : Nat) c, m[id]? = some c → ∀ l ∈ c.lits, id ∈ occ.getD (l / 2) #[]
  occ_auth : ∀ (v id : Nat), id ∈ occ.getD v #[] → ∀ c, m[id]? = some c → ∃ l ∈ c.lits, l / 2 = v
  key_cov : ∀ (id : Nat) c, m[id]? = some c → id ∈ nidx.getD (keyF c) #[]
  key_auth : ∀ k (id : Nat), id ∈ nidx.getD k #[] → ∀ c, m[id]? = some c → keyF c = k

/-- The index invariant on the components of a state: every id of the
database is below the id counter; every filed id is below `upTo ≤ nextId`;
the ids of the database below `upTo` are covered; every filed id present in
the database is authentic. -/
structure IdxInvC (db : Std.HashMap Nat FConstr) (nextId : Nat) (occ : OccIdx)
    (nidx : KeyIdx) (upTo : Nat) : Prop where
  db_lt : ∀ (id : Nat) c, db[id]? = some c → id < nextId
  upTo_le : upTo ≤ nextId
  occ_lt : ∀ (v id : Nat), id ∈ occ.getD v #[] → id < upTo
  key_lt : ∀ k (id : Nat), id ∈ nidx.getD k #[] → id < upTo
  occ_cov : ∀ (id : Nat) c, db[id]? = some c → id < upTo → ∀ l ∈ c.lits, id ∈ occ.getD (l / 2) #[]
  occ_auth : ∀ (v id : Nat), id ∈ occ.getD v #[] → ∀ c, db[id]? = some c → ∃ l ∈ c.lits, l / 2 = v
  key_cov : ∀ (id : Nat) c, db[id]? = some c → id < upTo → id ∈ nidx.getD (keyF c) #[]
  key_auth : ∀ k (id : Nat), id ∈ nidx.getD k #[] → ∀ c, db[id]? = some c → keyF c = k

/-- The index invariant of a fast state. -/
def IdxInv (s : FBoolCheckState) : Prop :=
  IdxInvC s.db s.nextId s.occIdx s.normIdx s.idxUpTo

/-! ### Linear goal tests

`trivialByPairF`, `impliesSyntacticL` and the goal tests built from them
(ReflectFast.lean) equal the verified tests. -/

theorem litCode_negate (l : Sat.PB.Literal) : litCode l.negate = litCode l ^^^ 1 := by
  apply NormRefine.litOfCode_inj
  rw [NormRefine.litOfCode_xor, NormRefine.litOfCode_litCode, NormRefine.litOfCode_litCode]

theorem trivialByPair_iff (G : Constr) :
    trivialByPair G = true ↔ ∃ t ∈ G.terms, ∃ u ∈ G.terms,
      u.2 = t.2.negate ∧ G.degree ≤ t.1 ∧ G.degree ≤ u.1 := by
  unfold trivialByPair
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.le_min]

/-- The linear pair test equals the verified one. -/
theorem trivialByPairF_eq (G : Constr) : trivialByPairF G = trivialByPair G := by
  unfold trivialByPairF
  split
  · rfl
  · apply Bool.eq_iff_iff.mpr
    rw [trivialByPair_iff]
    simp only [Std.HashSet.contains_ofList, List.any_eq_true, List.contains_iff_mem,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨c, ⟨t, ⟨ht, h1⟩, rfl⟩, ⟨u, ⟨hu, h2⟩, e⟩⟩
      refine ⟨t, ht, u, hu, ?_, h1, h2⟩
      have := congrArg litOfCode e
      rw [NormRefine.litOfCode_xor, NormRefine.litOfCode_litCode,
        NormRefine.litOfCode_litCode] at this
      exact this
    · rintro ⟨t, ht, u, hu, e, h1, h2⟩
      refine ⟨encLit t.2, ⟨t, ⟨ht, h1⟩, rfl⟩, ⟨u, ⟨hu, h2⟩, ?_⟩⟩
      show litCode u.2 = litCode t.2 ^^^ 1
      rw [e, litCode_negate]

theorem fromFConstr_rawFConstr (c : Constr) : fromFConstr (rawFConstr c) = c :=
  fromFConstr_toFConstr c

/-- The implication test on long constraints through the hash map equals the
verified one. -/
theorem impliesSyntacticL_eq (S T : Constr) : impliesSyntacticL S T = impliesSyntactic S T := by
  unfold impliesSyntacticL
  split
  · rfl
  · have hw : ∀ c : Constr, FWF (rawFConstr c) := fun c => by
      show (c.terms.toArray.map (·.1)).size = (c.terms.toArray.map (encLit ·.2)).size; simp
    rw [impliesSyntacticF_eq _ _ (hw S) (hw T), fromFConstr_rawFConstr, fromFConstr_rawFConstr]

theorem hashGoalsCoveredF_eq (subst : List (Nat × Sat.PB.SubstVal)) (C nC : Constr)
    (obj : Objective) (proved : List (String × Constr)) :
    hashGoalsCoveredF subst C nC obj proved = hashGoalsCovered subst C nC obj proved := by
  unfold hashGoalsCoveredF hashGoalsCovered
  simp only [trivialByPairF_eq, impliesSyntacticL_eq]

theorem domHashCoveredF_eq (nC : Constr)
    (proved : List (String × Constr × Option PBCatcher.ScopeKind)) (gid : String) (G : Constr) :
    domHashCoveredF nC proved gid G = domHashCovered nC proved gid G := by
  unfold domHashCoveredF domHashCovered
  simp only [trivialByPairF_eq, impliesSyntacticL_eq]

theorem domOrderGoalsCoveredF_eq (nC : Constr)
    (proved : List (String × Constr × Option PBCatcher.ScopeKind)) :
    ∀ (j : Nat) (gs : List Constr),
      domOrderGoalsCoveredF nC proved j gs = domOrderGoalsCovered nC proved j gs
  | _, [] => rfl
  | j, G :: gs => by
    unfold domOrderGoalsCoveredF domOrderGoalsCovered
    rw [domHashCoveredF_eq, domOrderGoalsCoveredF_eq nC proved (j + 1) gs]

theorem domObjCoveredF_eq (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (obj : Objective) (proved : List (String × Constr × Option PBCatcher.ScopeKind))
    (gid : String) :
    domObjCoveredF subst nC obj proved gid = domObjCovered subst nC obj proved gid := by
  unfold domObjCoveredF domObjCovered
  rw [domHashCoveredF_eq]

theorem objuGoalCoveredF_eq (gid : String) (G : Constr) (proved : List (String × Constr)) :
    objuGoalCoveredF gid G proved = objuGoalCovered gid G proved := by
  unfold objuGoalCoveredF objuGoalCovered
  rw [trivialByPairF_eq]

/-! ### Generic loop lemmas -/

/-- A `for` loop in `Id` whose state is `⟨none, s⟩` while running and whose
body either continues (`P a`) or stops with `some false` (`¬ P a`) computes
`L.all P`; `Inv` is an invariant of the running state. -/
theorem forIn_early {α σ : Type} (P : α → Bool) (Inv : σ → Prop)
    (f : α → Option Bool × σ → Id (ForInStep (Option Bool × σ)))
    (hf : ∀ a s, Inv s →
      (P a = true ∧ ∃ s', Inv s' ∧ f a ⟨none, s⟩ = pure (.yield ⟨none, s'⟩)) ∨
      (P a = false ∧ ∃ s', f a ⟨none, s⟩ = pure (.done ⟨some false, s'⟩))) :
    ∀ (L : List α) (s : σ), Inv s →
      (Id.run (forIn L ⟨none, s⟩ f)).fst = (if L.all P then none else some false) ∧
      (L.all P = true → Inv (Id.run (forIn L ⟨none, s⟩ f)).snd) := by
  intro L
  induction L with
  | nil => intro s hs; exact ⟨rfl, fun _ => hs⟩
  | cons a L ih =>
    intro s hs
    rcases hf a s hs with ⟨hP, s', hs', he⟩ | ⟨hP, s', he⟩
    · simp only [List.forIn_cons, he, pure_bind, List.all_cons, hP, Bool.true_and]
      exact ih s' hs'
    · simp only [List.forIn_cons, he, pure_bind, List.all_cons, hP, Bool.false_and]
      exact ⟨rfl, fun h => absurd h Bool.false_ne_true⟩

/-- A `for` loop in `Id` that keeps `true` and stops with `false` at the first
element failing `g` computes `L.all g`. -/
theorem forIn_allTrue {α : Type} (g : α → Bool) (f : α → Bool → Id (ForInStep Bool))
    (hf : ∀ a, f a true = if g a then pure (.yield true) else pure (.done false)) :
    ∀ L : List α, Id.run (forIn L true f) = L.all g := by
  intro L
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.forIn_cons, hf, List.all_cons]
    cases g a
    · rfl
    · simp only [ite_true, pure_bind, Bool.true_and]; exact ih

/-! ### Keys and `constrMatchNorm` -/

theorem cmp_code (a b : Nat × Sat.PB.Literal) :
    (decide (a.snd.var < b.snd.var) ||
        a.snd.var == b.snd.var &&
          match a.snd, b.snd with
          | Sat.PB.Literal.pos _, Sat.PB.Literal.neg _ => true
          | _, _ => false) =
      decide ((a.1, encLit a.2).2 < (b.1, encLit b.2).2) := by
  obtain ⟨x, la⟩ := a
  obtain ⟨y, lb⟩ := b
  cases la <;> cases lb <;> rw [Bool.eq_iff_iff] <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] <;>
    simp only [Sat.PB.Literal.var, encLit, PBCatcher.litCode, Bool.false_eq_true, and_false,
      and_true, or_false] <;> omega

theorem key_match_aux (r : Sat.PB.Term → Sat.PB.Term → Bool)
    (hr : ∀ x y, r x y = decide ((x.1, encLit x.2).2 < (y.1, encLit y.2).2)) (a b : Constr) :
    (a.degree == b.degree && a.terms.length == b.terms.length &&
      a.terms.mergeSort r == b.terms.mergeSort r) = decide (constrKey a = constrKey b) := by
  have hm : ∀ ts : List Sat.PB.Term, (ts.map fun t => (t.1, encLit t.2)).mergeSort
      (fun x y => decide (x.2 < y.2)) = (ts.mergeSort r).map (fun t => (t.1, encLit t.2)) :=
    fun ts => (List.map_mergeSort (fun x _ y _ => hr x y)).symm
  simp only [constrKey, hm]
  have hinj : ∀ l1 l2 : List Sat.PB.Term,
      l1.map (fun t => (t.1, encLit t.2)) = l2.map (fun t => (t.1, encLit t.2)) ↔ l1 = l2 := by
    intro l1 l2
    constructor
    · intro h
      induction l1 generalizing l2 with
      | nil => cases l2 <;> simp_all
      | cons x xs ih =>
        cases l2 with
        | nil => simp at h
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          have := litCode_inj h2
          rw [ih ys h3]
          obtain ⟨_, _⟩ := x; obtain ⟨_, _⟩ := y
          simp_all
    · intro h; rw [h]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq, hinj]
  constructor
  · intro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · intro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [← List.length_mergeSort (le := r) a.terms, h3, List.length_mergeSort]

theorem constrMatchNorm_eq_key (a b : Constr) :
    constrMatchNorm a b = decide (constrKey a = constrKey b) := by
  unfold constrMatchNorm
  exact key_match_aux _ cmp_code a b

/-- The hash part of `hashKey`, as a function of the sorted key `constrKey`. -/
def keyHash (k : Nat × List (Nat × Nat)) : Nat × List (Nat × Nat) :=
  (k.1, [((k.2.foldl (fun h p => h + termHash p.1 p.2) 0).toNat, 0)])

/-- `hashKey` factors through `constrKey`: the wrapping sum of the term hashes
does not depend on the term order, and `constrKey` sorts a permutation of the
terms. -/
theorem hashKey_eq_keyHash (c : Constr) : hashKey c = keyHash (constrKey c) := by
  unfold hashKey keyHash constrKey
  simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and]
  have hperm := List.mergeSort_perm (c.terms.map fun t => (t.1, encLit t.2))
    (fun a b => decide (a.2 < b.2))
  rw [hperm.foldl_eq' (fun x _ y _ z => by
    rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_comm (termHash x.1 x.2)]), List.foldl_map]

/-- Constraints that `constrMatchNorm` accepts have equal hash keys. -/
theorem hashKey_eq_of_match {a b : Constr} (h : constrMatchNorm a b = true) :
    hashKey a = hashKey b := by
  rw [constrMatchNorm_eq_key, decide_eq_true_eq] at h
  rw [hashKey_eq_keyHash, hashKey_eq_keyHash, h]

/-! ### Decoding lemmas -/

theorem terms_snd (c : FConstr) (hwf : FWF c) :
    (fromFConstr c).terms.map Prod.snd = c.lits.toList.map decLit := by
  rw [fromFConstr_terms, Array.toList_eq_range'_map c.lits, List.map_map, List.map_map, hwf]
  rfl

theorem all_terms_snd (c : FConstr) (hwf : FWF c) (p : Sat.PB.Literal → Bool) :
    (fromFConstr c).terms.all (fun t => p t.2) = c.lits.toList.all (fun l => p (decLit l)) := by
  have h := congrArg (fun L => L.all p) (terms_snd c hwf)
  simp only [List.all_map] at h
  exact h

theorem termsAuxFree_fromF (A : List Nat) (c : FConstr) (hwf : FWF c) :
    termsAuxFree A (fromFConstr c).terms = c.lits.toList.all (fun l => decide (l / 2 ∉ A)) := by
  unfold termsAuxFree
  rw [all_terms_snd c hwf (fun l => decide (l.var ∉ A))]
  simp only [decLit_var]

theorem touchedSatisfied_fromF (subst : List (Nat × Sat.PB.SubstVal)) (c : FConstr)
    (hwf : FWF c) :
    touchedSatisfied subst (fromFConstr c).terms =
      c.lits.toList.all (fun l => litSetTrue subst (decLit l)) := by
  unfold touchedSatisfied
  exact all_terms_snd c hwf (litSetTrue subst)

theorem encLit_decLit (l : Nat) : encLit (decLit l) = l := by
  show litCode (litOfCode l) = l
  unfold litOfCode
  split <;> simp only [litCode] <;> rename_i h <;> simp at h <;> omega

/-- The array form of the key is the key of the decoded constraint. -/
theorem hashKeyF_eq (c : FConstr) : hashKeyF c = hashKey (fromFConstr c) := by
  unfold hashKeyF hashKey
  rw [fromFConstr_terms, fromFConstr_degree, List.foldl_map]
  simp only [Id.run_bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [forIn_Id_yield _ _ _ (fun i h => h + termHash c.coeffs[i]! c.lits[i]!) (fun _ _ => rfl)]
  simp only [Id.run_pure, termAt, encLit_decLit]

theorem keyF_eq (c : FConstr) (hwf : FWF c) (hs : SplitInv c) :
    keyF c = hashKey (normalizeConstr (fromFConstr c)) := by
  unfold keyF
  rw [hashKeyF_eq]
  rw [normalizeFConstr_eq c hwf hs]

theorem DBRel_some {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) {id : Nat} {D : Constr} (h : db[id]? = some D) :
    ∃ c, fdb[id]? = some c ∧ D = fromFConstr c := by
  have := hrel id
  rw [h] at this
  cases hc : fdb[id]? with
  | none => rw [hc] at this; simp at this
  | some c => rw [hc] at this; simp only [Option.map_some, Option.some.injEq] at this
              exact ⟨c, rfl, this.symm⟩

theorem DBRel_some' {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) {id : Nat} {c : FConstr} (h : fdb[id]? = some c) :
    db[id]? = some (fromFConstr c) := by
  rw [← hrel id, h]; rfl

theorem mem_toList_db {db : Std.HashMap Nat Constr} {p : Nat × Constr} :
    p ∈ db.toList ↔ db[p.1]? = some p.2 :=
  Std.HashMap.mem_toList_iff_getElem?_eq_some

/-! ### "Already in the database": `inDbIdx` = `constrInDB` -/

theorem inDbIdx_eq_getD (nidx : KeyIdx) (lookupDb : Std.HashMap Nat FConstr) (nG : Constr) :
    inDbIdx nidx lookupDb nG =
      (nidx.getD (hashKey nG) #[]).toList.any (fun id => match lookupDb[id]? with
        | some c => constrMatchNorm nG (normalizeConstr (fromFConstr c))
        | none => false) := by
  unfold inDbIdx
  rw [Std.HashMap.getD_eq_getD_getElem?, Array.any_toList]
  cases nidx[hashKey nG]? with
  | none => simp
  | some _ => rfl

/-- The key lookup answers the "already in the database" test of the verified
checker, given coverage of the key index for the queried database (every hit
is confirmed with `constrMatchNorm`, so authenticity of the index is not
needed). -/
theorem inDbIdx_eq (nidx : KeyIdx) (fdb : Std.HashMap Nat FConstr)
    (db : Std.HashMap Nat Constr) (G : Constr)
    (hrel : DBRel fdb db) (hinv : DBInv fdb)
    (hcov : ∀ (id : Nat) c, fdb[id]? = some c → id ∈ nidx.getD (keyF c) #[])
    (_hauth : ∀ k (id : Nat), id ∈ nidx.getD k #[] → ∀ c, fdb[id]? = some c → keyF c = k) :
    inDbIdx nidx fdb (normalizeConstr G) = constrInDB G db := by
  rw [inDbIdx_eq_getD]
  unfold constrInDB
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨id, _, hc⟩
    cases hcid : fdb[id]? with
    | none => rw [hcid] at hc; exact absurd hc Bool.false_ne_true
    | some c =>
      rw [hcid] at hc
      exact ⟨(id, fromFConstr c), mem_toList_db.2 (DBRel_some' hrel hcid), hc⟩
  · rintro ⟨⟨id, D⟩, hmem, hm⟩
    obtain ⟨c, hc, rfl⟩ := DBRel_some hrel (mem_toList_db.1 hmem)
    obtain ⟨hw, hs⟩ := hinv id c hc
    have hk : keyF c = hashKey (normalizeConstr G) := by
      rw [keyF_eq c hw hs]; exact (hashKey_eq_of_match hm).symm
    refine ⟨id, ?_, ?_⟩
    · have := hcov id c hc
      rw [hk] at this
      exact Array.mem_def.1 this
    · rw [hc]; exact hm

/-! ### Aux freshness: `domFreshF` = `domFresh` -/

/-- The database part of the freshness test, answered by the occurrence
index, given its coverage and authenticity for the queried database. -/
theorem occFresh_eq (A : List Nat) (occ : OccIdx) (fdb : Std.HashMap Nat FConstr)
    (db : Std.HashMap Nat Constr) (hrel : DBRel fdb db) (hwf : DBWF fdb)
    (hcov : ∀ (id : Nat) c, fdb[id]? = some c → ∀ l ∈ c.lits, id ∈ occ.getD (l / 2) #[])
    (hauth : ∀ (v id : Nat), id ∈ occ.getD v #[] → ∀ c, fdb[id]? = some c →
      ∃ l ∈ c.lits, l / 2 = v) :
    (A.all fun a => (occ.getD a #[]).all fun id => !fdb.contains id) =
      db.toList.all (fun p => termsAuxFree A p.2.terms) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro h ⟨id, D⟩ hmem
    obtain ⟨c, hc, rfl⟩ := DBRel_some hrel (mem_toList_db.1 hmem)
    simp only
    rw [termsAuxFree_fromF A c (hwf id c hc), List.all_eq_true]
    intro l hl
    simp only [decide_eq_true_eq]
    intro hA
    have h1 := h (l / 2) hA
    rw [← Array.all_toList, List.all_eq_true] at h1
    have h2 := h1 id (Array.mem_def.1 (hcov id c hc l (Array.mem_def.2 hl)))
    rw [Std.HashMap.contains_eq_isSome_getElem?, hc] at h2
    simp at h2
  · intro h a ha
    rw [← Array.all_toList, List.all_eq_true]
    intro id hid
    cases hc : fdb[id]? with
    | none => rw [Std.HashMap.contains_eq_isSome_getElem?, hc]; rfl
    | some c =>
      exfalso
      obtain ⟨l, hl, hlv⟩ := hauth a id (Array.mem_def.2 hid) c hc
      have h1 := h (id, fromFConstr c) (mem_toList_db.2 (DBRel_some' hrel hc))
      simp only at h1
      rw [termsAuxFree_fromF A c (hwf id c hc), List.all_eq_true] at h1
      have := h1 l (Array.mem_def.1 hl)
      rw [hlv] at this
      simp [ha] at this

theorem domFreshF_eq (A : List Nat) (occ : OccIdx) (fdb : Std.HashMap Nat FConstr)
    (db : Std.HashMap Nat Constr) (nc : Constr) (obj : Objective)
    (subst : List (Nat × Sat.PB.SubstVal)) (hrel : DBRel fdb db) (hwf : DBWF fdb)
    (hcov : ∀ (id : Nat) c, fdb[id]? = some c → ∀ l ∈ c.lits, id ∈ occ.getD (l / 2) #[])
    (hauth : ∀ (v id : Nat), id ∈ occ.getD v #[] → ∀ c, fdb[id]? = some c →
      ∃ l ∈ c.lits, l / 2 = v) :
    domFreshF A occ fdb nc obj subst = domFresh A db nc obj subst := by
  unfold domFreshF domFresh
  rw [occFresh_eq A occ fdb db hrel hwf hcov hauth]

/-! ### The fast database-goal loop -/

/-- `forIn_early` in equational form: the loop is named by an equation, so
that the body can be inferred from it. -/
theorem forIn_early' {α σ : Type} (P : α → Bool) (Inv : σ → Prop)
    (f : α → Option Bool × σ → Id (ForInStep (Option Bool × σ)))
    (hf : ∀ a s, Inv s →
      (P a = true ∧ ∃ s', Inv s' ∧ f a ⟨none, s⟩ = pure (.yield ⟨none, s'⟩)) ∨
      (P a = false ∧ ∃ s', f a ⟨none, s⟩ = pure (.done ⟨some false, s'⟩)))
    (L : List α) (s : σ) (X : Id (Option Bool × σ)) (hX : forIn L ⟨none, s⟩ f = X)
    (hs : Inv s) :
    X.run.fst = (if L.all P then none else some false) ∧ (L.all P = true → Inv X.run.snd) := by
  subst hX
  exact forIn_early P Inv f hf L s hs

theorem forIn_allTrue' {α : Type} (g : α → Bool) (f : α → Bool → Id (ForInStep Bool))
    (hf : ∀ a, f a true = if g a then pure (.yield true) else pure (.done false))
    (L : List α) (Y : Id Bool) (hY : forIn L true f = Y) : Y.run = L.all g := by
  subst hY
  exact forIn_allTrue g f hf L

/-- The map built by `dbGoalsCoveredF` from the witness (first binding wins)
answers `lookupSubst`. -/
theorem foldl_first
    (f : Std.HashMap Nat Sat.PB.SubstVal → Nat × Sat.PB.SubstVal → Std.HashMap Nat Sat.PB.SubstVal)
    (hf : ∀ m p, f m p = if m.contains p.1 then m else m.insert p.1 p.2) :
    ∀ (subst : List (Nat × Sat.PB.SubstVal)) (m : Std.HashMap Nat Sat.PB.SubstVal) (v : Nat),
      (subst.foldl f m)[v]? = (m[v]?).or (Sat.PB.lookupSubst subst v) := by
  intro subst
  induction subst with
  | nil => intro m v; simp only [List.foldl_nil, Sat.PB.lookupSubst]; cases m[v]? <;> rfl
  | cons p ps ih =>
    intro m v
    rw [List.foldl_cons, ih, hf]
    obtain ⟨w, sv⟩ := p
    simp only [Sat.PB.lookupSubst]
    by_cases hw : w = v
    · subst hw
      by_cases hc : m.contains w = true
      · simp only [hc, ite_true]
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hc
        obtain ⟨x, hx⟩ := hc
        rw [hx]; rfl
      · simp only [hc, Bool.false_eq_true, ite_false, Std.HashMap.getElem?_insert_self,
          beq_self_eq_true, ite_true]
        rw [Std.HashMap.contains_eq_isSome_getElem?] at hc
        cases h : m[w]? with
        | none => rfl
        | some _ => rw [h] at hc; simp at hc
    · have hwv : (w == v) = false := by simp [hw]
      simp only [hwv, Bool.false_eq_true, ite_false]
      split
      · rfl
      · rw [Std.HashMap.getElem?_insert]
        simp only [hwv, Bool.false_eq_true, ite_false]

theorem lookupSubst_key_mem {subst : List (Nat × Sat.PB.SubstVal)} {v : Nat} {sv : Sat.PB.SubstVal}
    (h : Sat.PB.lookupSubst subst v = some sv) : ∃ sv', (v, sv') ∈ subst := by
  induction subst with
  | nil => simp [Sat.PB.lookupSubst] at h
  | cons p ps ih =>
    obtain ⟨w, sw⟩ := p
    simp only [Sat.PB.lookupSubst] at h
    by_cases hw : w = v
    · subst hw; exact ⟨sw, List.mem_cons_self ..⟩
    · have hwv : (w == v) = false := by simp [hw]
      simp only [hwv, Bool.false_eq_true, ite_false] at h
      obtain ⟨sv', hm⟩ := ih h
      exact ⟨sv', List.mem_cons_of_mem _ hm⟩

/-- A literal that is not set true by the witness has a substituted variable. -/
theorem litSetTrue_false_mem {subst : List (Nat × Sat.PB.SubstVal)} {l : Nat}
    (h : litSetTrue subst (decLit l) = false) : ∃ sv', (l / 2, sv') ∈ subst := by
  unfold litSetTrue at h
  rw [decLit_var] at h
  cases hl : Sat.PB.lookupSubst subst (l / 2) with
  | none => rw [hl] at h; simp at h
  | some sv => exact lookupSubst_key_mem hl

theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x.run := rfl

/-- The database-goal test of `dbGoalsCoveredF` for one candidate constraint,
after the "all touched literals set true" test. -/
def dbGoalOkF (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (lookupDb : Std.HashMap Nat FConstr) (nidx : KeyIdx) (proved : List (String × Constr))
    (c : FConstr) : Bool :=
  (trivialByPairF (substGoal subst (fromFConstr c)) ||
      impliesSyntacticL (normalizeConstr (fromFConstr c)) (substGoal subst (fromFConstr c)) ||
      impliesSyntacticL nC (substGoal subst (fromFConstr c)) ||
      proved.any fun p => !p.fst.startsWith "#" &&
        constrMatchNorm (substGoal subst (fromFConstr c)) p.snd) ||
    inDbIdx nidx lookupDb (normalizeConstr (substGoal subst (fromFConstr c)))

/-- What `dbGoalsCoveredF` demands of a candidate id. -/
def candOkF (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool) (nidx : KeyIdx)
    (proved : List (String × Constr)) (id : Nat) : Bool :=
  !goalOk id || match goalDb[id]? with
    | none => true
    | some c => c.lits.toList.all (fun l => litSetTrue subst (decLit l)) ||
        dbGoalOkF subst nC lookupDb nidx proved c

/-- **Loop lemma.** `dbGoalsCoveredF` checks every candidate id of every
witness variable (no assumption on the indices). -/
theorem dbGoalsCoveredF_loop (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool) (occ : OccIdx)
    (nidx : KeyIdx) (proved : List (String × Constr)) :
    dbGoalsCoveredF subst nC goalDb lookupDb goalOk occ nidx proved =
      subst.all (fun a => (occ.getD a.1 #[]).toList.all
        (candOkF subst nC goalDb lookupDb goalOk nidx proved)) := by
  unfold dbGoalsCoveredF
  simp only [Id.run_bind]
  generalize hR : (forIn subst (⟨none, ∅⟩ : Option Bool × Std.HashSet Nat) _ : Id _) = R
  have key := forIn_early' (fun a => (occ.getD a.1 #[]).toList.all
      (candOkF subst nC goalDb lookupDb goalOk nidx proved))
    (fun seen : Std.HashSet Nat => ∀ x, seen.contains x = true →
      candOkF subst nC goalDb lookupDb goalOk nidx proved x = true) _ ?_ _ _ _ hR
    (by intro x hx; simp at hx)
  · rw [key.1]
    cases (subst.all fun a => (occ.getD a.1 #[]).toList.all
      (candOkF subst nC goalDb lookupDb goalOk nidx proved)) <;> rfl
  · intro a s hs
    simp only []
    generalize hX : (forIn (occ.getD a.fst #[]) (⟨none, s⟩ : Option Bool × Std.HashSet Nat)
      _ : Id _) = X
    rw [← Array.forIn_toList] at hX
    have key2 := forIn_early' (candOkF subst nC goalDb lookupDb goalOk nidx proved)
      (fun seen : Std.HashSet Nat => ∀ x, seen.contains x = true →
        candOkF subst nC goalDb lookupDb goalOk nidx proved x = true) _ ?_ _ _ _ hX hs
    · by_cases hall : ((occ.getD a.1 #[]).toList.all
          (candOkF subst nC goalDb lookupDb goalOk nidx proved)) = true
      · left
        refine ⟨hall, X.run.snd, key2.2 hall, ?_⟩
        simp only [hall, ite_true] at key2
        rw [id_bind, key2.1]
      · right
        simp only [Bool.not_eq_true] at hall
        refine ⟨hall, X.run.snd, ?_⟩
        simp only [hall, Bool.false_eq_true, ite_false] at key2
        rw [id_bind, key2.1]
    · intro id s hs
      simp only []
      have hins : ∀ x, (s.insert id).contains x = true →
          candOkF subst nC goalDb lookupDb goalOk nidx proved id = true →
          candOkF subst nC goalDb lookupDb goalOk nidx proved x = true := by
        intro x hx hid
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | hx
        · exact hid
        · exact hs x hx
      by_cases hc : s.contains id = true
      · left
        exact ⟨hs id hc, s, hs, by simp only [hc, ite_true]⟩
      · simp only [hc, Bool.false_eq_true, ite_false]
        cases hg : goalOk id with
        | false =>
          have hP : candOkF subst nC goalDb lookupDb goalOk nidx proved id = true := by
            simp [candOkF, hg]
          left
          exact ⟨hP, s.insert id, fun x hx => hins x hx hP, by simp⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          cases hdb : goalDb[id]? with
          | none =>
            have hP : candOkF subst nC goalDb lookupDb goalOk nidx proved id = true := by
              simp [candOkF, hdb]
            left
            exact ⟨hP, s.insert id, fun x hx => hins x hx hP, rfl⟩
          | some c =>
            simp only []
            generalize hY : (forIn c.lits true _ : Id Bool) = Y
            rw [← Array.forIn_toList] at hY
            have hYv := forIn_allTrue' (fun l => litSetTrue subst (decLit l)) _ ?_ _ _ hY
            · by_cases hall : (c.lits.toList.all fun l => litSetTrue subst (decLit l)) = true
              · have hP : candOkF subst nC goalDb lookupDb goalOk nidx proved id = true := by
                  simp only [candOkF, hg, hdb, hall, Bool.not_true, Bool.true_or, Bool.false_or]
                left
                refine ⟨hP, s.insert id, fun x hx => hins x hx hP, ?_⟩
                rw [id_bind, hYv, hall]
                rfl
              · simp only [Bool.not_eq_true] at hall
                rw [id_bind, hYv, hall]
                simp only [Bool.false_eq_true, ite_false]
                cases hok : dbGoalOkF subst nC lookupDb nidx proved c with
                | true =>
                  have hP : candOkF subst nC goalDb lookupDb goalOk nidx proved id = true := by
                    simp only [candOkF, hg, hdb, hall, hok, Bool.not_true,
                      Bool.or_true]
                  left
                  refine ⟨hP, s.insert id, fun x hx => hins x hx hP, ?_⟩
                  unfold dbGoalOkF at hok
                  simp only [hok, Bool.not_true, Bool.false_eq_true, ite_false]
                | false =>
                  have hP : candOkF subst nC goalDb lookupDb goalOk nidx proved id = false := by
                    simp only [candOkF, hg, hdb, hall, hok, Bool.not_true,
                      Bool.or_false]
                  right
                  refine ⟨hP, s.insert id, ?_⟩
                  unfold dbGoalOkF at hok
                  simp only [hok, Bool.not_false, ite_true]
            · intro l
              rw [foldl_first _ (fun _ _ => rfl) subst ∅ (l / 2)]
              simp only [Std.HashMap.getElem?_empty, Option.none_or]
              unfold litSetTrue
              simp only [decLit_var]
              generalize Sat.PB.lookupSubst subst (l / 2) = o
              simp only [decLit, PBCatcher.litOfCode]
              rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;>
                cases o with
                | none => simp
                | some sv => cases sv <;> simp [hl]

/-! ### The fast core-goal loop of `dom` -/

/-- The core-goal test of `dbGoalsCoveredDomF` for one candidate constraint,
after the "all touched literals set true" test. -/
def dbGoalOkDomF (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool) (nidx : KeyIdx) (proved : List (String × Constr × Option PBCatcher.ScopeKind))
    (c : FConstr) : Bool :=
  (trivialByPairF (substGoal subst (fromFConstr c)) ||
      impliesSyntacticL (normalizeConstr (fromFConstr c)) (substGoal subst (fromFConstr c)) ||
      impliesSyntacticL nC (substGoal subst (fromFConstr c)) ||
      proved.any (fun p => provLeqOk p.2.2 &&
        (!p.1.startsWith "#" && match p.1.toNat? with
          | some n => goalDb.contains n && goalOk n
          | none => false) &&
        constrMatchNorm (substGoal subst (fromFConstr c)) p.2.1)) ||
    inDbIdx nidx lookupDb (normalizeConstr (substGoal subst (fromFConstr c)))

/-- What `dbGoalsCoveredDomF` demands of a candidate id. -/
def candOkDomF (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool) (nidx : KeyIdx)
    (proved : List (String × Constr × Option PBCatcher.ScopeKind)) (id : Nat) : Bool :=
  !goalOk id || match goalDb[id]? with
    | none => true
    | some c => c.lits.toList.all (fun l => litSetTrue subst (decLit l)) ||
        dbGoalOkDomF subst nC goalDb lookupDb goalOk nidx proved c

/-- **Loop lemma.** `dbGoalsCoveredDomF` checks every candidate id of every
witness variable (no assumption on the indices). -/
theorem dbGoalsCoveredDomF_loop (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool) (occ : OccIdx)
    (nidx : KeyIdx) (proved : List (String × Constr × Option PBCatcher.ScopeKind)) :
    dbGoalsCoveredDomF subst nC goalDb lookupDb goalOk occ nidx proved =
      subst.all (fun a => (occ.getD a.1 #[]).toList.all
        (candOkDomF subst nC goalDb lookupDb goalOk nidx proved)) := by
  unfold dbGoalsCoveredDomF
  simp only [Id.run_bind]
  generalize hR : (forIn subst (⟨none, ∅⟩ : Option Bool × Std.HashSet Nat) _ : Id _) = R
  have key := forIn_early' (fun a => (occ.getD a.1 #[]).toList.all
      (candOkDomF subst nC goalDb lookupDb goalOk nidx proved))
    (fun seen : Std.HashSet Nat => ∀ x, seen.contains x = true →
      candOkDomF subst nC goalDb lookupDb goalOk nidx proved x = true) _ ?_ _ _ _ hR
    (by intro x hx; simp at hx)
  · rw [key.1]
    cases (subst.all fun a => (occ.getD a.1 #[]).toList.all
      (candOkDomF subst nC goalDb lookupDb goalOk nidx proved)) <;> rfl
  · intro a s hs
    simp only []
    generalize hX : (forIn (occ.getD a.fst #[]) (⟨none, s⟩ : Option Bool × Std.HashSet Nat)
      _ : Id _) = X
    rw [← Array.forIn_toList] at hX
    have key2 := forIn_early' (candOkDomF subst nC goalDb lookupDb goalOk nidx proved)
      (fun seen : Std.HashSet Nat => ∀ x, seen.contains x = true →
        candOkDomF subst nC goalDb lookupDb goalOk nidx proved x = true) _ ?_ _ _ _ hX hs
    · by_cases hall : ((occ.getD a.1 #[]).toList.all
          (candOkDomF subst nC goalDb lookupDb goalOk nidx proved)) = true
      · left
        refine ⟨hall, X.run.snd, key2.2 hall, ?_⟩
        simp only [hall, ite_true] at key2
        rw [id_bind, key2.1]
      · right
        simp only [Bool.not_eq_true] at hall
        refine ⟨hall, X.run.snd, ?_⟩
        simp only [hall, Bool.false_eq_true, ite_false] at key2
        rw [id_bind, key2.1]
    · intro id s hs
      simp only []
      have hins : ∀ x, (s.insert id).contains x = true →
          candOkDomF subst nC goalDb lookupDb goalOk nidx proved id = true →
          candOkDomF subst nC goalDb lookupDb goalOk nidx proved x = true := by
        intro x hx hid
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | hx
        · exact hid
        · exact hs x hx
      by_cases hc : s.contains id = true
      · left
        exact ⟨hs id hc, s, hs, by simp only [hc, ite_true]⟩
      · simp only [hc, Bool.false_eq_true, ite_false]
        cases hg : goalOk id with
        | false =>
          have hP : candOkDomF subst nC goalDb lookupDb goalOk nidx proved id = true := by
            simp [candOkDomF, hg]
          left
          exact ⟨hP, s.insert id, fun x hx => hins x hx hP, by simp⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          cases hdb : goalDb[id]? with
          | none =>
            have hP : candOkDomF subst nC goalDb lookupDb goalOk nidx proved id = true := by
              simp [candOkDomF, hdb]
            left
            exact ⟨hP, s.insert id, fun x hx => hins x hx hP, rfl⟩
          | some c =>
            simp only []
            generalize hY : (forIn c.lits true _ : Id Bool) = Y
            rw [← Array.forIn_toList] at hY
            have hYv := forIn_allTrue' (fun l => litSetTrue subst (decLit l)) _ ?_ _ _ hY
            · by_cases hall : (c.lits.toList.all fun l => litSetTrue subst (decLit l)) = true
              · have hP : candOkDomF subst nC goalDb lookupDb goalOk nidx proved id = true := by
                  simp only [candOkDomF, hg, hdb, hall, Bool.not_true, Bool.true_or, Bool.false_or]
                left
                refine ⟨hP, s.insert id, fun x hx => hins x hx hP, ?_⟩
                rw [id_bind, hYv, hall]
                rfl
              · simp only [Bool.not_eq_true] at hall
                rw [id_bind, hYv, hall]
                simp only [Bool.false_eq_true, ite_false]
                split
                · rename_i hno
                  have hok : dbGoalOkDomF subst nC goalDb lookupDb goalOk nidx proved c = false := by
                    rw [Bool.not_eq_eq_eq_not, Bool.not_true] at hno; exact hno
                  have hP : candOkDomF subst nC goalDb lookupDb goalOk nidx proved id = false := by
                    simp only [candOkDomF, hg, hdb, hall, hok, Bool.not_true, Bool.or_false]
                  right
                  exact ⟨hP, s.insert id, rfl⟩
                · rename_i hno
                  have hok : dbGoalOkDomF subst nC goalDb lookupDb goalOk nidx proved c = true := by
                    rw [Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_false] at hno; exact hno
                  have hP : candOkDomF subst nC goalDb lookupDb goalOk nidx proved id = true := by
                    simp only [candOkDomF, hg, hdb, hall, hok, Bool.not_true, Bool.or_true]
                  left
                  exact ⟨hP, s.insert id, fun x hx => hins x hx hP, rfl⟩
            · intro l
              rw [foldl_first _ (fun _ _ => rfl) subst ∅ (l / 2)]
              simp only [Std.HashMap.getElem?_empty, Option.none_or]
              unfold litSetTrue
              simp only [decLit_var]
              generalize Sat.PB.lookupSubst subst (l / 2) = o
              simp only [decLit, PBCatcher.litOfCode]
              rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;>
                cases o with
                | none => simp
                | some sv => cases sv <;> simp [hl]


/-! ### Database goals: the fast checks equal the verified ones -/

theorem getElem?_filter_id {β : Type} (m : Std.HashMap Nat β) (g : Nat → Bool) (id : Nat) :
    (m.filter fun i _ => g i)[id]? = if g id then m[id]? else none := by
  rw [Std.HashMap.getElem?_filter']
  cases m[id]? <;> cases g id <;> rfl

theorem contains_filter_id {β : Type} (m : Std.HashMap Nat β) (g : Nat → Bool) (id : Nat) :
    (m.filter fun i _ => g i).contains id = (m.contains id && g id) := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?,
    getElem?_filter_id]
  cases m[id]? <;> cases g id <;> rfl

/-- `all` over a filtered map. -/
theorem all_filter_toList (m : Std.HashMap Nat Constr) (g : Nat → Bool) (Q : Constr → Bool) :
    (m.filter fun i _ => g i).toList.all (fun p => Q p.2) =
      m.toList.all (fun p => !g p.1 || Q p.2) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro h ⟨id, D⟩ hm
    have hm' := mem_toList_db.1 hm
    cases hg : g id with
    | false => simp
    | true =>
      have := h (id, D) (mem_toList_db.2 (by rw [getElem?_filter_id, hg]; exact hm'))
      simp only at this
      simp [this]
  · rintro h ⟨id, D⟩ hm
    have hm' := mem_toList_db.1 hm
    rw [getElem?_filter_id] at hm'
    cases hg : g id with
    | false => rw [hg] at hm'; simp at hm'
    | true =>
      rw [hg] at hm'
      have := h (id, D) (mem_toList_db.2 hm')
      simp only [hg, Bool.not_true, Bool.false_or] at this
      exact this

/-- The verified database goal of a decoded fast constraint, in the shape of
the fast loop. -/
theorem dbGoalCovered_fromF (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (lookupDb : Std.HashMap Nat FConstr) (lookupDbV : Std.HashMap Nat Constr) (nidx : KeyIdx)
    (proved : List (String × Constr)) (c : FConstr) (hwf : FWF c)
    (hrelL : DBRel lookupDb lookupDbV) (hinvL : DBInv lookupDb)
    (hkcov : ∀ (id : Nat) c, lookupDb[id]? = some c → id ∈ nidx.getD (keyF c) #[])
    (hkauth : ∀ k (id : Nat), id ∈ nidx.getD k #[] → ∀ c, lookupDb[id]? = some c → keyF c = k) :
    dbGoalCovered subst nC lookupDbV proved (fromFConstr c) =
      (c.lits.toList.all (fun l => litSetTrue subst (decLit l)) ||
        dbGoalOkF subst nC lookupDb nidx proved c) := by
  unfold dbGoalCovered dbGoalOkF
  rw [touchedSatisfied_fromF subst c hwf, inDbIdx_eq nidx lookupDb lookupDbV _ hrelL hinvL hkcov hkauth,
    trivialByPairF_eq, impliesSyntacticL_eq, impliesSyntacticL_eq]

/-- **Database goals of `red` and checked `delc`.** Under coverage of the
occurrence index for the goal database and coverage plus authenticity of the
key index for the lookup database, the index-based check computes the
verified conjunct `goalDb.toList.all (dbGoalCovered ...)`, restricted to the
ids accepted by `goalOk`. -/
theorem dbGoalsCoveredF_eq (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalDbV lookupDbV : Std.HashMap Nat Constr)
    (goalOk : Nat → Bool) (occ : OccIdx) (nidx : KeyIdx) (proved : List (String × Constr))
    (hrelG : DBRel goalDb goalDbV) (hwfG : DBWF goalDb)
    (hocc : ∀ (id : Nat) c, goalDb[id]? = some c → ∀ l ∈ c.lits, id ∈ occ.getD (l / 2) #[])
    (hrelL : DBRel lookupDb lookupDbV) (hinvL : DBInv lookupDb)
    (hkcov : ∀ (id : Nat) c, lookupDb[id]? = some c → id ∈ nidx.getD (keyF c) #[])
    (hkauth : ∀ k (id : Nat), id ∈ nidx.getD k #[] → ∀ c, lookupDb[id]? = some c → keyF c = k) :
    dbGoalsCoveredF subst nC goalDb lookupDb goalOk occ nidx proved =
      goalDbV.toList.all (fun p => !goalOk p.1 || dbGoalCovered subst nC lookupDbV proved p.2) := by
  rw [dbGoalsCoveredF_loop, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro h ⟨id, D⟩ hm
    obtain ⟨c, hc, rfl⟩ := DBRel_some hrelG (mem_toList_db.1 hm)
    simp only
    rw [dbGoalCovered_fromF subst nC lookupDb lookupDbV nidx proved c (hwfG id c hc) hrelL hinvL
      hkcov hkauth]
    cases hg : goalOk id with
    | false => rfl
    | true =>
      cases hall : c.lits.toList.all (fun l => litSetTrue subst (decLit l)) with
      | true => simp
      | false =>
        obtain ⟨l, hl, hlf⟩ : ∃ l ∈ c.lits.toList, litSetTrue subst (decLit l) = false := by
          rw [List.all_eq_false] at hall
          obtain ⟨l, hl, h⟩ := hall
          exact ⟨l, hl, by simpa using h⟩
        obtain ⟨sv, hsv⟩ := litSetTrue_false_mem hlf
        have h1 := h (l / 2, sv) hsv
        rw [List.all_eq_true] at h1
        have h2 := h1 id (Array.mem_def.1 (hocc id c hc l (Array.mem_def.2 hl)))
        simp only [candOkF, hg, hc, hall, Bool.not_true, Bool.false_or] at h2
        simp [h2]
  · intro h a _
    rw [List.all_eq_true]
    intro id _
    unfold candOkF
    cases hg : goalOk id with
    | false => rfl
    | true =>
      cases hc : goalDb[id]? with
      | none => rfl
      | some c =>
        have := h (id, fromFConstr c) (mem_toList_db.2 (DBRel_some' hrelG hc))
        simp only [hg, Bool.not_true, Bool.false_or] at this
        rw [dbGoalCovered_fromF subst nC lookupDb lookupDbV nidx proved c (hwfG id c hc) hrelL
          hinvL hkcov hkauth] at this
        simp only [Bool.not_true, Bool.false_or]
        exact this

/-- `dbGoalsCoveredF_eq` with the goal database restricted by `goalOk`, the
shape of `redStep` under `strengthening_to_core`. -/
theorem dbGoalsCoveredF_eq_filter (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalDbV lookupDbV : Std.HashMap Nat Constr)
    (goalOk : Nat → Bool) (occ : OccIdx) (nidx : KeyIdx) (proved : List (String × Constr))
    (hrelG : DBRel goalDb goalDbV) (hwfG : DBWF goalDb)
    (hocc : ∀ (id : Nat) c, goalDb[id]? = some c → ∀ l ∈ c.lits, id ∈ occ.getD (l / 2) #[])
    (hrelL : DBRel lookupDb lookupDbV) (hinvL : DBInv lookupDb)
    (hkcov : ∀ (id : Nat) c, lookupDb[id]? = some c → id ∈ nidx.getD (keyF c) #[])
    (hkauth : ∀ k (id : Nat), id ∈ nidx.getD k #[] → ∀ c, lookupDb[id]? = some c → keyF c = k) :
    dbGoalsCoveredF subst nC goalDb lookupDb goalOk occ nidx proved =
      (goalDbV.filter fun i _ => goalOk i).toList.all
        (fun p => dbGoalCovered subst nC lookupDbV proved p.2) := by
  rw [all_filter_toList]
  exact dbGoalsCoveredF_eq subst nC goalDb lookupDb goalDbV lookupDbV goalOk occ nidx proved
    hrelG hwfG hocc hrelL hinvL hkcov hkauth

/-- `dbGoalsCoveredF_eq` without restriction (`red` without
`strengthening_to_core`, checked `delc`, the spec chain of `def_order`). -/
theorem dbGoalsCoveredF_eq_all (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalDbV lookupDbV : Std.HashMap Nat Constr)
    (occ : OccIdx) (nidx : KeyIdx) (proved : List (String × Constr))
    (hrelG : DBRel goalDb goalDbV) (hwfG : DBWF goalDb)
    (hocc : ∀ (id : Nat) c, goalDb[id]? = some c → ∀ l ∈ c.lits, id ∈ occ.getD (l / 2) #[])
    (hrelL : DBRel lookupDb lookupDbV) (hinvL : DBInv lookupDb)
    (hkcov : ∀ (id : Nat) c, lookupDb[id]? = some c → id ∈ nidx.getD (keyF c) #[])
    (hkauth : ∀ k (id : Nat), id ∈ nidx.getD k #[] → ∀ c, lookupDb[id]? = some c → keyF c = k) :
    dbGoalsCoveredF subst nC goalDb lookupDb (fun _ => true) occ nidx proved =
      goalDbV.toList.all (fun p => dbGoalCovered subst nC lookupDbV proved p.2) := by
  rw [dbGoalsCoveredF_eq subst nC goalDb lookupDb goalDbV lookupDbV _ occ nidx proved
    hrelG hwfG hocc hrelL hinvL hkcov hkauth]
  simp only [Bool.not_true, Bool.false_or]

/-- The verified core goal of a decoded fast constraint, in the shape of the
fast loop. -/
theorem dbGoalCoveredDom_fromF (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalDbV lookupDbV : Std.HashMap Nat Constr)
    (goalOk : Nat → Bool) (nidx : KeyIdx)
    (proved : List (String × Constr × Option PBCatcher.ScopeKind)) (c : FConstr) (hwf : FWF c)
    (hrelG : DBRel goalDb goalDbV)
    (hrelL : DBRel lookupDb lookupDbV) (hinvL : DBInv lookupDb)
    (hkcov : ∀ (id : Nat) c, lookupDb[id]? = some c → id ∈ nidx.getD (keyF c) #[])
    (hkauth : ∀ k (id : Nat), id ∈ nidx.getD k #[] → ∀ c, lookupDb[id]? = some c → keyF c = k) :
    dbGoalCoveredDom subst nC (goalDbV.filter fun i _ => goalOk i) lookupDbV proved
        (fromFConstr c) =
      (c.lits.toList.all (fun l => litSetTrue subst (decLit l)) ||
        dbGoalOkDomF subst nC goalDb lookupDb goalOk nidx proved c) := by
  unfold dbGoalCoveredDom dbGoalOkDomF
  rw [touchedSatisfied_fromF subst c hwf, inDbIdx_eq nidx lookupDb lookupDbV _ hrelL hinvL hkcov hkauth,
    trivialByPairF_eq, impliesSyntacticL_eq, impliesSyntacticL_eq]
  have hany : ∀ G : Constr,
      (proved.any fun p => provLeqOk p.2.2 && idInDb (goalDbV.filter fun i _ => goalOk i) p.1 &&
        constrMatchNorm G p.2.1) =
      (proved.any fun p => provLeqOk p.2.2 &&
        (!p.1.startsWith "#" && match p.1.toNat? with
          | some n => goalDb.contains n && goalOk n
          | none => false) &&
        constrMatchNorm G p.2.1) := by
    intro G
    congr 1
    funext p
    unfold idInDb
    congr 2
    cases p.1.toNat? with
    | none => rfl
    | some n =>
      simp only
      rw [contains_filter_id, Std.HashMap.contains_eq_isSome_getElem?,
        Std.HashMap.contains_eq_isSome_getElem?, ← hrelG n]
      cases goalDb[n]? <;> rfl
  simp only [hany]

/-- **Core goals of `dom`.** Under the same index assumptions as
`dbGoalsCoveredF_eq`, the index-based check computes the verified conjunct
`goalDb.toList.all (dbGoalCoveredDom subst nC goalDb lookupDb proved ·)` with
the goal database `goalDbV` restricted by `goalOk` (the core). -/
theorem dbGoalsCoveredDomF_eq (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalDbV lookupDbV : Std.HashMap Nat Constr)
    (goalOk : Nat → Bool) (occ : OccIdx) (nidx : KeyIdx)
    (proved : List (String × Constr × Option PBCatcher.ScopeKind))
    (hrelG : DBRel goalDb goalDbV) (hwfG : DBWF goalDb)
    (hocc : ∀ (id : Nat) c, goalDb[id]? = some c → ∀ l ∈ c.lits, id ∈ occ.getD (l / 2) #[])
    (hrelL : DBRel lookupDb lookupDbV) (hinvL : DBInv lookupDb)
    (hkcov : ∀ (id : Nat) c, lookupDb[id]? = some c → id ∈ nidx.getD (keyF c) #[])
    (hkauth : ∀ k (id : Nat), id ∈ nidx.getD k #[] → ∀ c, lookupDb[id]? = some c → keyF c = k) :
    dbGoalsCoveredDomF subst nC goalDb lookupDb goalOk occ nidx proved =
      (goalDbV.filter fun i _ => goalOk i).toList.all
        (fun p => dbGoalCoveredDom subst nC (goalDbV.filter fun i _ => goalOk i) lookupDbV
          proved p.2) := by
  rw [all_filter_toList, dbGoalsCoveredDomF_loop, Bool.eq_iff_iff, List.all_eq_true,
    List.all_eq_true]
  constructor
  · rintro h ⟨id, D⟩ hm
    obtain ⟨c, hc, rfl⟩ := DBRel_some hrelG (mem_toList_db.1 hm)
    simp only
    rw [dbGoalCoveredDom_fromF subst nC goalDb lookupDb goalDbV lookupDbV goalOk nidx proved c
      (hwfG id c hc) hrelG hrelL hinvL hkcov hkauth]
    cases hg : goalOk id with
    | false => rfl
    | true =>
      cases hall : c.lits.toList.all (fun l => litSetTrue subst (decLit l)) with
      | true => simp
      | false =>
        obtain ⟨l, hl, hlf⟩ : ∃ l ∈ c.lits.toList, litSetTrue subst (decLit l) = false := by
          rw [List.all_eq_false] at hall
          obtain ⟨l, hl, h⟩ := hall
          exact ⟨l, hl, by simpa using h⟩
        obtain ⟨sv, hsv⟩ := litSetTrue_false_mem hlf
        have h1 := h (l / 2, sv) hsv
        rw [List.all_eq_true] at h1
        have h2 := h1 id (Array.mem_def.1 (hocc id c hc l (Array.mem_def.2 hl)))
        simp only [candOkDomF, hg, hc, hall, Bool.not_true, Bool.false_or] at h2
        simp [h2]
  · intro h a _
    rw [List.all_eq_true]
    intro id _
    unfold candOkDomF
    cases hg : goalOk id with
    | false => rfl
    | true =>
      cases hc : goalDb[id]? with
      | none => rfl
      | some c =>
        have := h (id, fromFConstr c) (mem_toList_db.2 (DBRel_some' hrelG hc))
        simp only [hg, Bool.not_true, Bool.false_or] at this
        rw [dbGoalCoveredDom_fromF subst nC goalDb lookupDb goalDbV lookupDbV goalOk nidx proved c
          (hwfG id c hc) hrelG hrelL hinvL hkcov hkauth] at this
        simp only [Bool.not_true, Bool.false_or]
        exact this

/-! ### Building the indices: `indexConstr` and `extendIdx` -/

/-- The update of an occurrence list by `indexConstr`. -/
def altF (id : Nat) (o : Option (Array Nat)) : Option (Array Nat) :=
  match o with
  | none => some #[id]
  | some a => if (decide (a.size > 0) && a[a.size - 1]! == id) = true then some a
    else some (a.push id)

theorem mem_altF_getD (id x : Nat) (o : Option (Array Nat)) :
    x ∈ (altF id o).getD #[] ↔ x ∈ o.getD #[] ∨ x = id := by
  cases o with
  | none => simp [altF]
  | some a =>
    simp only [altF, Option.getD_some]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      constructor
      · exact Or.inl
      · rintro (h | rfl)
        · exact h
        · rw [getElem!_pos a (a.size - 1) (by omega)] at h2
          rw [← h2]
          exact Array.getElem_mem _
    · simp [Array.mem_push]

theorem mem_alter_occ (o : OccIdx) (w id v x : Nat) :
    x ∈ (o.alter w (altF id)).getD v #[] ↔ x ∈ o.getD v #[] ∨ (x = id ∧ w = v) := by
  rw [Std.HashMap.getD_alter]
  by_cases hw : w = v
  · subst hw
    simp only [beq_self_eq_true, ite_true, mem_altF_getD, Std.HashMap.getD_eq_getD_getElem?,
      and_true]
  · have : (w == v) = false := by simp [hw]
    simp only [this, Bool.false_eq_true, ite_false, hw, and_false, or_false]

theorem mem_fold_occ (id v x : Nat) :
    ∀ (L : List Nat) (o : OccIdx),
      x ∈ (L.foldl (fun o l => o.alter (l / 2) (altF id)) o).getD v #[] ↔
        x ∈ o.getD v #[] ∨ (x = id ∧ ∃ l ∈ L, l / 2 = v) := by
  intro L
  induction L with
  | nil => intro o; simp
  | cons l L ih =>
    intro o
    rw [List.foldl_cons, ih, mem_alter_occ]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, l', hl', h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, l, List.mem_cons_self .., h2⟩
      · exact Or.inr ⟨h1, l', List.mem_cons_of_mem _ hl', h2⟩
    · rintro (h | ⟨h1, l', hl', h2⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hl' with rfl | hl'
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, l', hl', h2⟩

theorem indexConstr_eq (occ : OccIdx) (nidx : KeyIdx) (id : Nat) (c : FConstr) :
    indexConstr occ nidx id c =
      (c.lits.toList.foldl (fun o l => o.alter (l / 2) (altF id)) occ,
        nidx.alter (keyF c) fun o => some ((o.getD #[]).push id)) := by
  unfold indexConstr
  simp only [Id.run_bind, ← Array.forIn_toList]
  rw [forIn_Id_yield _ _ _ (fun l o => o.alter (l / 2) (altF id)) ?h]
  · rfl
  · intro a b; rfl

theorem mem_indexConstr_occ (occ : OccIdx) (nidx : KeyIdx) (id : Nat) (c : FConstr) (v x : Nat) :
    x ∈ (indexConstr occ nidx id c).1.getD v #[] ↔
      x ∈ occ.getD v #[] ∨ (x = id ∧ ∃ l ∈ c.lits, l / 2 = v) := by
  rw [indexConstr_eq, mem_fold_occ]
  simp only [Array.mem_def]

theorem mem_indexConstr_key (occ : OccIdx) (nidx : KeyIdx) (id : Nat) (c : FConstr)
    (k : Nat × List (Nat × Nat)) (x : Nat) :
    x ∈ (indexConstr occ nidx id c).2.getD k #[] ↔
      x ∈ nidx.getD k #[] ∨ (x = id ∧ k = keyF c) := by
  rw [indexConstr_eq]
  simp only
  rw [Std.HashMap.getD_alter]
  by_cases hk : keyF c = k
  · subst hk
    simp only [beq_self_eq_true, ite_true, Option.getD_some, Array.mem_push,
      Std.HashMap.getD_eq_getD_getElem?, and_true]
  · have : (keyF c == k) = false := by simp [hk]
    simp only [this, Bool.false_eq_true, ite_false]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, rfl⟩)
      · exact h
      · exact absurd rfl hk

/-- Loop state step of `extendIdx` for an item selected by `sel`. -/
def idxG {α : Type} (sel : α → Option (Nat × FConstr)) (a : α)
    (r : OccIdx × KeyIdx × Nat) : OccIdx × KeyIdx × Nat :=
  match sel a with
  | some p => ⟨(indexConstr r.1 r.2.1 p.1 p.2).1, (indexConstr r.1 r.2.1 p.1 p.2).2, r.2.2 + 1⟩
  | none => r

theorem idxG_fold {α : Type} (sel : α → Option (Nat × FConstr)) :
    ∀ (L : List α) (r0 : OccIdx × KeyIdx × Nat),
      (∀ v x, x ∈ (L.foldl (fun b a => idxG sel a b) r0).1.getD v #[] ↔
        x ∈ r0.1.getD v #[] ∨ ∃ a ∈ L, ∃ c, sel a = some (x, c) ∧ ∃ l ∈ c.lits, l / 2 = v) ∧
      (∀ k x, x ∈ (L.foldl (fun b a => idxG sel a b) r0).2.1.getD k #[] ↔
        x ∈ r0.2.1.getD k #[] ∨ ∃ a ∈ L, ∃ c, sel a = some (x, c) ∧ k = keyF c) := by
  intro L
  induction L with
  | nil => intro r0; simp
  | cons a L ih =>
    intro r0
    obtain ⟨ih1, ih2⟩ := ih (idxG sel a r0)
    rw [List.foldl_cons]
    refine ⟨fun v x => ?_, fun k x => ?_⟩
    · rw [ih1]
      unfold idxG
      cases hs : sel a with
      | none =>
        simp only
        constructor
        · rintro (h | ⟨a', ha', h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h⟩
        · rintro (h | ⟨a', ha', c, hc, h⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 ha' with rfl | ha'
            · rw [hs] at hc; simp at hc
            · exact Or.inr ⟨a', ha', c, hc, h⟩
      | some p =>
        obtain ⟨id, c⟩ := p
        simp only
        rw [mem_indexConstr_occ]
        constructor
        · rintro ((h | ⟨rfl, h⟩) | ⟨a', ha', h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a, List.mem_cons_self .., c, hs, h⟩
          · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h⟩
        · rintro (h | ⟨a', ha', c', hc, h⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 ha' with rfl | ha'
            · rw [hs] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hc
              obtain ⟨rfl, rfl⟩ := hc
              exact Or.inl (Or.inr ⟨rfl, h⟩)
            · exact Or.inr ⟨a', ha', c', hc, h⟩
    · rw [ih2]
      unfold idxG
      cases hs : sel a with
      | none =>
        simp only
        constructor
        · rintro (h | ⟨a', ha', h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h⟩
        · rintro (h | ⟨a', ha', c, hc, h⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 ha' with rfl | ha'
            · rw [hs] at hc; simp at hc
            · exact Or.inr ⟨a', ha', c, hc, h⟩
      | some p =>
        obtain ⟨id, c⟩ := p
        simp only
        rw [mem_indexConstr_key]
        constructor
        · rintro ((h | ⟨rfl, h⟩) | ⟨a', ha', h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a, List.mem_cons_self .., c, hs, h⟩
          · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h⟩
        · rintro (h | ⟨a', ha', c', hc, h⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 ha' with rfl | ha'
            · rw [hs] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hc
              obtain ⟨rfl, rfl⟩ := hc
              exact Or.inl (Or.inr ⟨rfl, h⟩)
            · exact Or.inr ⟨a', ha', c', hc, h⟩

theorem not_mem_empty_getD {β : Type} [BEq β] [Hashable β] [LawfulBEq β] (k : β) (x : Nat) :
    x ∉ (∅ : Std.HashMap β (Array Nat)).getD k #[] := by
  rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_empty]
  simp

/-- Incremental extension preserves the invariant and covers everything below
the id counter. -/
theorem inv_extend_incr (db : Std.HashMap Nat FConstr) (n : Nat) (occ : OccIdx) (nidx : KeyIdx)
    (u cnt : Nat) (h : IdxInvC db n occ nidx u) :
    IdxInvC db n
      ((List.range' u (n - u)).foldl
        (fun b a => idxG (fun id => (db[id]?).map (fun c => (id, c))) a b) ⟨occ, nidx, cnt⟩).1
      ((List.range' u (n - u)).foldl
        (fun b a => idxG (fun id => (db[id]?).map (fun c => (id, c))) a b) ⟨occ, nidx, cnt⟩).2.1
      n := by
  obtain ⟨hO, hK⟩ := idxG_fold (fun id => (db[id]?).map (fun c => (id, c)))
    (List.range' u (n - u)) ⟨occ, nidx, cnt⟩
  have hsel : ∀ (a x : Nat) c, (db[a]?).map (fun c => (a, c)) = some (x, c) → x = a ∧ db[x]? = some c := by
    intro a x c hs
    cases ha : db[a]? with
    | none => rw [ha] at hs; simp at hs
    | some c' =>
      rw [ha] at hs
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨rfl, ha⟩
  have hmem : ∀ a, a ∈ List.range' u (n - u) ↔ u ≤ a ∧ a < n := by
    intro a; rw [List.mem_range'_1]; omega
  refine ⟨h.db_lt, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v x hx
    rcases (hO v x).1 hx with hx | ⟨a, ha, c, hs, _⟩
    · exact Nat.lt_of_lt_of_le (h.occ_lt v x hx) h.upTo_le
    · obtain ⟨rfl, _⟩ := hsel a x c hs
      exact ((hmem x).1 ha).2
  · intro k x hx
    rcases (hK k x).1 hx with hx | ⟨a, ha, c, hs, _⟩
    · exact Nat.lt_of_lt_of_le (h.key_lt k x hx) h.upTo_le
    · obtain ⟨rfl, _⟩ := hsel a x c hs
      exact ((hmem x).1 ha).2
  · intro x c hc hxn l hl
    apply (hO (l / 2) x).2
    by_cases hxu : x < u
    · exact Or.inl (h.occ_cov x c hc hxu l hl)
    · refine Or.inr ⟨x, (hmem x).2 ⟨by omega, hxn⟩, c, by rw [hc]; rfl, l, hl, rfl⟩
  · intro v x hx c hc
    rcases (hO v x).1 hx with hx | ⟨a, _, c', hs, hl⟩
    · exact h.occ_auth v x hx c hc
    · obtain ⟨rfl, hc'⟩ := hsel a x c' hs
      rw [hc] at hc'
      cases hc'
      exact hl
  · intro x c hc hxn
    apply (hK (keyF c) x).2
    by_cases hxu : x < u
    · exact Or.inl (h.key_cov x c hc hxu)
    · exact Or.inr ⟨x, (hmem x).2 ⟨by omega, hxn⟩, c, by rw [hc]; rfl, rfl⟩
  · intro k x hx c hc
    rcases (hK k x).1 hx with hx | ⟨a, _, c', hs, hk⟩
    · exact h.key_auth k x hx c hc
    · obtain ⟨rfl, hc'⟩ := hsel a x c' hs
      rw [hc] at hc'
      cases hc'
      exact hk.symm

/-- A rebuild from scratch establishes the invariant with everything below
the id counter covered. -/
theorem inv_rebuild (db : Std.HashMap Nat FConstr) (n cnt : Nat)
    (hlt : ∀ (id : Nat) c, db[id]? = some c → id < n) :
    IdxInvC db n
      (db.toList.foldl (fun b a => idxG (fun p => some p) a b) ⟨∅, ∅, cnt⟩).1
      (db.toList.foldl (fun b a => idxG (fun p => some p) a b) ⟨∅, ∅, cnt⟩).2.1
      n := by
  obtain ⟨hO, hK⟩ := idxG_fold (fun p : Nat × FConstr => some p) db.toList ⟨∅, ∅, cnt⟩
  have hsel : ∀ (a : Nat × FConstr) x c, a ∈ db.toList → some a = some (x, c) → db[x]? = some c := by
    intro a x c ha hs
    simp only [Option.some.injEq] at hs
    subst hs
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.1 ha
  refine ⟨hlt, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v x hx
    rcases (hO v x).1 hx with hx | ⟨a, ha, c, hs, _⟩
    · exact absurd hx (not_mem_empty_getD _ _)
    · exact hlt x c (hsel a x c ha hs)
  · intro k x hx
    rcases (hK k x).1 hx with hx | ⟨a, ha, c, hs, _⟩
    · exact absurd hx (not_mem_empty_getD _ _)
    · exact hlt x c (hsel a x c ha hs)
  · intro x c hc _ l hl
    exact (hO (l / 2) x).2 (Or.inr ⟨(x, c), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hc, c,
      rfl, l, hl, rfl⟩)
  · intro v x hx c hc
    rcases (hO v x).1 hx with hx | ⟨a, ha, c', hs, hl⟩
    · exact absurd hx (not_mem_empty_getD _ _)
    · have hc' := hsel a x c' ha hs
      rw [hc] at hc'
      cases hc'
      exact hl
  · intro x c hc _
    exact (hK (keyF c) x).2 (Or.inr ⟨(x, c), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hc, c,
      rfl, rfl⟩)
  · intro k x hx c hc
    rcases (hK k x).1 hx with hx | ⟨a, ha, c', hs, hk⟩
    · exact absurd hx (not_mem_empty_getD _ _)
    · have hc' := hsel a x c' ha hs
      rw [hc] at hc'
      cases hc'
      exact hk.symm

/-- **`extendIdx`.** It changes only the four index fields, sets `idxUpTo` to
the id counter, and preserves the invariant. -/
theorem extendIdx_spec (st : FBoolCheckState) (h : IdxInv st) :
    (∃ o n c, st.extendIdx =
      { st with occIdx := o, normIdx := n, idxUpTo := st.nextId, idxCount := c }) ∧
    IdxInv st.extendIdx := by
  unfold FBoolCheckState.extendIdx
  by_cases h1 : st.idxUpTo = st.nextId
  · have h1' : (st.idxUpTo == st.nextId) = true := by simp [h1]
    simp only [h1', ite_true]
    refine ⟨⟨st.occIdx, st.normIdx, st.idxCount, ?_⟩, h⟩
    show st = _
    cases st
    simp only at h1 ⊢
    subst h1
    rfl
  · have h1' : (st.idxUpTo == st.nextId) = false := by simp [h1]
    simp only [h1', Bool.false_eq_true, ite_false]
    by_cases hr : (st.idxUpTo == 0 || decide (st.idxCount > 2 * st.db.size + 1024)) = true
    · simp only [hr, ite_true, Std.HashMap.forIn_eq_forIn_toList]
      rw [forIn_Id_yield _ _ _ (fun a b => idxG (fun p => some p) a b) ?hy1]
      · simp only [pure_bind, Id.run_pure]
        exact ⟨⟨_, _, _, rfl⟩, inv_rebuild st.db st.nextId 0 h.db_lt⟩
      · intro a b; rfl
    · simp only [hr, Bool.false_eq_true, ite_false, Std.Legacy.Range.forIn_eq_forIn_range',
        Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
      rw [forIn_Id_yield _ _ _
        (fun a b => idxG (fun id => (st.db[id]?).map (fun c => (id, c))) a b) ?hy2]
      · simp only [pure_bind, Id.run_pure]
        exact ⟨⟨_, _, _, rfl⟩, inv_extend_incr st.db st.nextId st.occIdx st.normIdx st.idxUpTo
          st.idxCount h⟩
      · intro a b
        simp only [idxG]
        cases st.db[a]? <;> rfl

theorem extendIdx_fields (st : FBoolCheckState) (h : IdxInv st) :
    st.extendIdx.db = st.db ∧ st.extendIdx.nextId = st.nextId ∧
      st.extendIdx.idxUpTo = st.nextId := by
  obtain ⟨o, n, c, he⟩ := (extendIdx_spec st h).1
  rw [he]
  exact ⟨rfl, rfl, rfl⟩

/-- The invariant with everything below the id counter indexed gives the
promise the checks need. -/
theorem IdxInvC.covers {db : Std.HashMap Nat FConstr} {n : Nat} {occ : OccIdx} {nidx : KeyIdx}
    (h : IdxInvC db n occ nidx n) : IdxCovers occ nidx db :=
  ⟨fun id c hc => h.occ_cov id c hc (h.db_lt id c hc), h.occ_auth,
    fun id c hc => h.key_cov id c hc (h.db_lt id c hc), h.key_auth⟩

/-- **The state after `extendIdx` satisfies the promise of the checks.** -/
theorem extendIdx_covers (st : FBoolCheckState) (h : IdxInv st) :
    IdxCovers st.extendIdx.occIdx st.extendIdx.normIdx st.extendIdx.db := by
  have h2 := (extendIdx_spec st h).2
  have hf := extendIdx_fields st h
  unfold IdxInv at h2
  rw [hf.2.2, ← hf.2.1] at h2
  exact h2.covers

theorem IdxCovers.mono {occ : OccIdx} {nidx : KeyIdx} {m1 m2 : Std.HashMap Nat FConstr}
    (h : IdxCovers occ nidx m2) (hs : SubMap m1 m2) : IdxCovers occ nidx m1 :=
  ⟨fun id c hc => h.occ_cov id c (hs id c hc), fun v id hv c hc => h.occ_auth v id hv c (hs id c hc),
    fun id c hc => h.key_cov id c (hs id c hc), fun k id hk c hc => h.key_auth k id hk c (hs id c hc)⟩

/-! ### Preservation of the invariant by database and counter updates -/

theorem IdxInvC.submap {db db' : Std.HashMap Nat FConstr} {n : Nat} {occ : OccIdx}
    {nidx : KeyIdx} {u : Nat} (h : IdxInvC db n occ nidx u) (hs : SubMap db' db) :
    IdxInvC db' n occ nidx u :=
  ⟨fun id c hc => h.db_lt id c (hs id c hc), h.upTo_le, h.occ_lt, h.key_lt,
    fun id c hc => h.occ_cov id c (hs id c hc), fun v id hv c hc => h.occ_auth v id hv c (hs id c hc),
    fun id c hc => h.key_cov id c (hs id c hc), fun k id hk c hc => h.key_auth k id hk c (hs id c hc)⟩

theorem IdxInvC.bump {db : Std.HashMap Nat FConstr} {n n' : Nat} {occ : OccIdx}
    {nidx : KeyIdx} {u : Nat} (h : IdxInvC db n occ nidx u) (hn : n ≤ n') :
    IdxInvC db n' occ nidx u :=
  ⟨fun id c hc => Nat.lt_of_lt_of_le (h.db_lt id c hc) hn, Nat.le_trans h.upTo_le hn, h.occ_lt,
    h.key_lt, h.occ_cov, h.occ_auth, h.key_cov, h.key_auth⟩

/-- Insertion at a fresh id (at or above the id counter, hence above every
indexed id). -/
theorem IdxInvC.insert {db : Std.HashMap Nat FConstr} {n : Nat} {occ : OccIdx}
    {nidx : KeyIdx} {u : Nat} (h : IdxInvC db n occ nidx u) {i n' : Nat} (c : FConstr)
    (hi : n ≤ i) (hn : i < n') :
    IdxInvC (db.insert i c) n' occ nidx u := by
  have hne : ∀ x, x < u → (i == x) = false := by
    intro x hx; have := h.upTo_le; simp only [beq_eq_false_iff_ne]; omega
  refine ⟨?_, by have := h.upTo_le; omega, h.occ_lt, h.key_lt, ?_, ?_, ?_, ?_⟩
  · intro id c' hc
    rw [Std.HashMap.getElem?_insert] at hc
    split at hc
    · rename_i he; simp only [beq_iff_eq] at he; omega
    · have := h.db_lt id c' hc; omega
  · intro id c' hc hu l hl
    rw [Std.HashMap.getElem?_insert, hne id hu] at hc
    exact h.occ_cov id c' hc hu l hl
  · intro v id hv c' hc
    rw [Std.HashMap.getElem?_insert, hne id (h.occ_lt v id hv)] at hc
    exact h.occ_auth v id hv c' hc
  · intro id c' hc hu
    rw [Std.HashMap.getElem?_insert, hne id hu] at hc
    exact h.key_cov id c' hc hu
  · intro k id hk c' hc
    rw [Std.HashMap.getElem?_insert, hne id (h.key_lt k id hk)] at hc
    exact h.key_auth k id hk c' hc

theorem IdxInvC.insertAll {occ : OccIdx} {nidx : KeyIdx} {u : Nat} :
    ∀ (cs : List Constr) (db : Std.HashMap Nat FConstr) (n i : Nat),
      IdxInvC db n occ nidx u → n ≤ i → IdxInvC (insertAllF db i cs) (i + cs.length) occ nidx u := by
  intro cs
  induction cs with
  | nil => intro db n i h hi; simpa [insertAllF] using h.bump hi
  | cons c cs ih =>
    intro db n i h hi
    simp only [insertAllF, List.length_cons]
    have := ih (db.insert i (toFConstr c)) (i + 1) (i + 1)
      (h.insert (toFConstr c) hi (Nat.lt_succ_self i)) (Nat.le_refl _)
    rw [show i + (cs.length + 1) = i + 1 + cs.length by omega]
    exact this

theorem SubMap.refl (m : Std.HashMap Nat FConstr) : SubMap m m := fun _ _ h => h

theorem SubMap.trans {m1 m2 m3 : Std.HashMap Nat FConstr} (h1 : SubMap m1 m2) (h2 : SubMap m2 m3) :
    SubMap m1 m3 := fun id c h => h2 id c (h1 id c h)

theorem SubMap.erase (m : Std.HashMap Nat FConstr) (i : Nat) : SubMap (m.erase i) m := by
  intro id c h
  rw [Std.HashMap.getElem?_erase] at h
  split at h
  · simp at h
  · exact h

theorem SubMap.filter (m : Std.HashMap Nat FConstr) (f : Nat → FConstr → Bool) :
    SubMap (m.filter f) m := by
  intro id c h
  rw [Std.HashMap.getElem?_filter'] at h
  cases hm : m[id]? with
  | none => rw [hm] at h; simp at h
  | some c' =>
    rw [hm] at h
    simp only [Option.filter_some] at h
    split at h
    · exact h
    · simp at h

theorem SubMap.foldl_erase :
    ∀ (ids : List Nat) (m : Std.HashMap Nat FConstr),
      SubMap (ids.foldl (fun db id => db.erase id) m) m := by
  intro ids
  induction ids with
  | nil => intro m; exact SubMap.refl m
  | cons i is ih => intro m; exact (ih (m.erase i)).trans (SubMap.erase m i)

/-- The invariant of a state is a property of five of its fields. -/
theorem IdxInv.of_fields {db : Std.HashMap Nat FConstr} {n : Nat} {occ : OccIdx}
    {nidx : KeyIdx} {u : Nat} (h : IdxInvC db n occ nidx u) (s : FBoolCheckState)
    (h1 : s.db = db) (h2 : s.nextId = n) (h3 : s.occIdx = occ) (h4 : s.normIdx = nidx)
    (h5 : s.idxUpTo = u) : IdxInv s := by
  unfold IdxInv; rw [h1, h2, h3, h4, h5]; exact h

/-- A local database (`withLocalDb`) starts with empty indices. -/
theorem IdxInv.withLocalDb (st : FBoolCheckState) (db : Std.HashMap Nat FConstr) (n : Nat)
    (hlt : ∀ (id : Nat) c, db[id]? = some c → id < n) : IdxInv (st.withLocalDb db n) :=
  ⟨hlt, Nat.zero_le _, fun _ _ hx => absurd hx (not_mem_empty_getD _ _),
    fun _ _ hx => absurd hx (not_mem_empty_getD _ _), fun _ _ _ hu => absurd hu (Nat.not_lt_zero _),
    fun _ _ hx => absurd hx (not_mem_empty_getD _ _), fun _ _ _ hu => absurd hu (Nat.not_lt_zero _),
    fun _ _ hx => absurd hx (not_mem_empty_getD _ _)⟩

theorem mkFDBRec_lt : ∀ (cs : List Constr) (i id : Nat) (c : FConstr),
    (mkFDBRec cs i)[id]? = some c → id < i + cs.length := by
  intro cs
  induction cs with
  | nil => intro i id c h; simp [mkFDBRec] at h
  | cons c0 cs ih =>
    intro i id c h
    simp only [mkFDBRec] at h
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i he; simp only [beq_iff_eq] at he; simp only [List.length_cons]; omega
    · have := ih (i + 1) id c h; simp only [List.length_cons]; omega

theorem empty_lt (n id : Nat) (c : FConstr) (h : (∅ : Std.HashMap Nat FConstr)[id]? = some c) :
    id < n := by
  rw [Std.HashMap.getElem?_empty] at h; simp at h

theorem fromConstrs_fold_lt (constrs : List Constr) :
    ∀ (db : Std.HashMap Nat FConstr) (i : Nat), (∀ (id : Nat) c, db[id]? = some c → id < i) →
      (∀ (id : Nat) c, (constrs.foldl (fun (p : Std.HashMap Nat FConstr × Nat) c =>
          (p.1.insert p.2 (normalizeFConstr (toFConstr c)), p.2 + 1)) (db, i)).1[id]? = some c →
        id < i + constrs.length) := by
  induction constrs with
  | nil => intro db i h id c hc; simpa using h id c hc
  | cons c0 cs ih =>
    intro db i h id c hc
    simp only [List.foldl_cons] at hc
    have := ih (db.insert i (normalizeFConstr (toFConstr c0))) (i + 1) (by
      intro id' c' hc'
      rw [Std.HashMap.getElem?_insert] at hc'
      split at hc'
      · rename_i he; simp only [beq_iff_eq] at he; omega
      · have := h id' c' hc'; omega) id c hc
    simp only [List.length_cons]; omega

/-- The initial state satisfies the invariant (empty indices). -/
theorem IdxInv.fromConstrs (constrs : Array Constr) (numVars : Nat) (objective : Objective)
    (offset : Int) : IdxInv (FBoolCheckState.fromConstrs constrs numVars objective offset) := by
  refine ⟨?_, Nat.zero_le _, fun _ _ hx => absurd hx (not_mem_empty_getD _ _),
    fun _ _ hx => absurd hx (not_mem_empty_getD _ _), fun _ _ _ hu => absurd hu (Nat.not_lt_zero _),
    fun _ _ hx => absurd hx (not_mem_empty_getD _ _), fun _ _ _ hu => absurd hu (Nat.not_lt_zero _),
    fun _ _ hx => absurd hx (not_mem_empty_getD _ _)⟩
  intro id c hc
  simp only [FBoolCheckState.fromConstrs, ← Array.foldl_toList] at hc
  have := fromConstrs_fold_lt constrs.toList ∅ 1 (fun id c h => empty_lt 1 id c h) id c
  simp only [Array.length_toList] at this
  simp only [FBoolCheckState.fromConstrs]
  have := this hc
  omega

/-! ### Id counter monotonicity of the subproof drivers -/

/-- The step executor never lowers the id counter. -/
def ExecMono (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState) :
    Prop :=
  ∀ s steps s', execFn s steps = some s' → s.nextId ≤ s'.nextId

theorem processFRedItems_mono
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (goalOf : String → Option Constr) :
    ∀ (items : List PBCatcher.ProofStep) st proved fin proved',
      processFRedItems execFn goalOf st items proved = some (fin, proved') →
        st.nextId ≤ fin.nextId := by
  intro items
  induction items with
  | nil =>
    intro st proved fin proved' h
    simp only [processFRedItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact Nat.le_refl _
  | cons item rest ih =>
    intro st proved fin proved' h
    unfold processFRedItems at h
    (try simp only at h); split at h
    · (try simp only at h); split at h
      · simp at h
      · (try simp only at h); split at h
        · simp at h
        · (try simp only at h)
          split at h
          all_goals
            (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · have h1 := ih _ _ _ _ h
                  have h2 := hm _ _ _ hfin
                  simp only at h1 h2
                  omega
                · simp at h
              · simp at h
    · (try simp only at h); split at h
      · (try simp only at h); split at h
        · rename_i st' hst'
          exact Nat.le_trans (hm _ _ _ hst') (ih _ _ _ _ h)
        · simp at h
      · simp at h

theorem processFGoalItems_mono
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (cur : Option PBCatcher.ScopeKind) :
    ∀ (items : List PBCatcher.ProofStep) st proved contras fin proved' contras',
      processFGoalItems execFn goalOf strictId strictPrem cur st items proved contras =
        some (fin, proved', contras') → st.nextId ≤ fin.nextId := by
  intro items
  induction items with
  | nil =>
    intro st proved contras fin proved' contras' h
    simp only [processFGoalItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact Nat.le_refl _
  | cons item rest ih =>
    intro st proved contras fin proved' contras' h
    unfold processFGoalItems at h
    (try simp only at h); split at h
    · (try simp only at h); split at h
      · simp at h
      · (try simp only at h); split at h
        · (try simp only at h)
          split at h
          all_goals
            (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · have h1 := ih _ _ _ _ _ _ h
                  have h2 := hm _ _ _ hfin
                  simp only at h1 h2
                  omega
                · simp at h
              · simp at h
        · (try simp only at h); split at h
          · simp at h
          · (try simp only at h)
            split at h
            all_goals
              (try simp only at h); split at h
              · simp at h
              · rename_i fin0 hfin
                (try simp only at h); split at h
                · (try simp only at h); split at h
                  · have h1 := ih _ _ _ _ _ _ h
                    have h2 := hm _ _ _ hfin
                    simp only at h1 h2
                    omega
                  · simp at h
                · simp at h
    · (try simp only at h); split at h
      · (try simp only at h); split at h
        · rename_i st' hst'
          exact Nat.le_trans (hm _ _ _ hst') (ih _ _ _ _ _ _ h)
        · simp at h
      · simp at h

theorem processFScopedItems_mono
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (scopePrem : PBCatcher.ScopeKind → Option (List Constr)) :
    ∀ (items : List PBCatcher.ProofStep) st proved contras fin proved' contras',
      processFScopedItems execFn goalOf strictId strictPrem scopePrem st items proved contras =
        some (fin, proved', contras') → st.nextId ≤ fin.nextId := by
  intro items
  induction items with
  | nil =>
    intro st proved contras fin proved' contras' h
    simp only [processFScopedItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact Nat.le_refl _
  | cons item rest ih =>
    intro st proved contras fin proved' contras' h
    unfold processFScopedItems at h
    (try simp only at h); split at h
    · (try simp only at h); split at h
      · simp at h
      · (try simp only at h)
        split at h
        all_goals
          (try simp only at h); split at h
          · simp at h
          · rename_i fin0 p0 c0 hfin
            have h1 := ih _ _ _ _ _ _ h
            have h2 := processFGoalItems_mono execFn hm goalOf strictId strictPrem _ _ _ _ _ _ _ _
              hfin
            simp only at h1 h2
            omega
    · (try simp only at h); split at h
      · simp at h
      · rename_i st' p0 c0 hst'
        exact Nat.le_trans
          (processFGoalItems_mono execFn hm goalOf strictId strictPrem _ _ _ _ _ _ _ _ hst')
          (ih _ _ _ _ _ _ h)

theorem ite_some_eq {b : Bool} {n m : Nat} (h : (if b = true then some n else none) = some m) :
    n = m := by
  split at h <;> simp_all

theorem some_of_ite_none {c : Prop} [Decidable c] {x : Option Nat} {m : Nat}
    (h : (if c then none else x) = some m) : x = some m := by
  split at h <;> simp_all

/-! ### The fast steps that read the indices preserve the invariant -/

theorem extendIdx_shape (st : FBoolCheckState) :
    ∃ o n c, st.extendIdx =
      { st with occIdx := o, normIdx := n, idxUpTo := st.nextId, idxCount := c } := by
  unfold FBoolCheckState.extendIdx
  by_cases h1 : st.idxUpTo = st.nextId
  · have h1' : (st.idxUpTo == st.nextId) = true := by simp [h1]
    simp only [h1', ite_true]
    refine ⟨st.occIdx, st.normIdx, st.idxCount, ?_⟩
    show st = _
    cases st
    simp only at h1 ⊢
    subst h1
    rfl
  · have h1' : (st.idxUpTo == st.nextId) = false := by simp [h1]
    simp only [h1', Bool.false_eq_true, ite_false]
    by_cases hr : (st.idxUpTo == 0 || decide (st.idxCount > 2 * st.db.size + 1024)) = true
    · simp only [hr, ite_true]
      exact ⟨_, _, _, rfl⟩
    · simp only [hr, Bool.false_eq_true, ite_false]
      exact ⟨_, _, _, rfl⟩

@[simp] theorem extendIdx_nextId (st : FBoolCheckState) : st.extendIdx.nextId = st.nextId := by
  obtain ⟨o, n, c, he⟩ := extendIdx_shape st; rw [he]

@[simp] theorem extendIdx_db (st : FBoolCheckState) : st.extendIdx.db = st.db := by
  obtain ⟨o, n, c, he⟩ := extendIdx_shape st; rw [he]

theorem IdxInv.extendIdx {st : FBoolCheckState} (h : IdxInv st) : IdxInv st.extendIdx :=
  (extendIdx_spec st h).2

theorem IdxInv.condExt {st : FBoolCheckState} (h : IdxInv st) (b : Bool) :
    IdxInv (if b = true then st.extendIdx else st) := by
  cases b
  · exact h
  · exact h.extendIdx

theorem condExt_nextId (st : FBoolCheckState) (b : Bool) :
    (if b = true then st.extendIdx else st).nextId = st.nextId := by
  cases b <;> simp

/-! ### Subproofs on the live database

A subproof that runs on the database itself (`frameStep`, `eraseIds`) leaves
the constraints with older ids unchanged (`execFStepsFuel_frame`); erasing the
ids it used restores the database (`eraseIds_restore`). -/

theorem eraseIds_getElem? : ∀ (k lo : Nat) (db : Std.HashMap Nat FConstr) (id : Nat),
    (eraseIds db lo k)[id]? = if lo ≤ id ∧ id < lo + k then none else db[id]?
  | 0, lo, db, id => by
    have h : ¬ (lo ≤ id ∧ id < lo + 0) := by omega
    simp only [eraseIds, h, ite_false]
  | k + 1, lo, db, id => by
    rw [eraseIds, eraseIds_getElem? k (lo + 1) (db.erase lo) id, Std.HashMap.getElem?_erase]
    by_cases h1 : lo + 1 ≤ id ∧ id < lo + 1 + k
    · have h1' : lo ≤ id ∧ id < lo + (k + 1) := by omega
      simp only [h1, h1', and_self, ↓reduceIte]
    · by_cases h2 : lo = id
      · subst h2
        have h1' : lo ≤ lo ∧ lo < lo + (k + 1) := by omega
        simp only [h1, h1', and_self, ↓reduceIte, beq_self_eq_true]
      · have h1' : ¬ (lo ≤ id ∧ id < lo + (k + 1)) := by omega
        have h2' : (lo == id) = false := beq_eq_false_iff_ne.mpr h2
        simp only [h1, h1', h2', ite_false, Bool.false_eq_true]

/-- **Restoring the database.** After a subproof that started at id `n0` on
`st` (every id of `st` below `n0`), left the ids below `n0` unchanged and
ended at id `f` (every id of `fin` below `f`), erasing the ids `n0 … f - 1`
gives back `st`, id by id. -/
theorem eraseIds_restore {st fin : Std.HashMap Nat FConstr} {n0 f : Nat}
    (hfr : ∀ id, id < n0 → fin[id]? = st[id]?)
    (hst : ∀ (id : Nat) c, st[id]? = some c → id < n0)
    (hfin : ∀ (id : Nat) c, fin[id]? = some c → id < f) (id : Nat) :
    (eraseIds fin n0 (f - n0))[id]? = st[id]? := by
  rw [eraseIds_getElem?]
  have hnone : st[id]? = none ∨ id < n0 := by
    cases hs : st[id]? with
    | none => exact Or.inl rfl
    | some c => exact Or.inr (hst id c hs)
  by_cases h1 : n0 ≤ id ∧ id < n0 + (f - n0)
  · simp only [h1, and_self, ↓reduceIte]
    rcases hnone with h | h
    · exact h.symm
    · omega
  · simp only [h1, ite_false]
    by_cases h2 : id < n0
    · exact hfr id h2
    · cases hf : fin[id]? with
      | none =>
        rcases hnone with h | h
        · exact h.symm
        · omega
      | some c => have := hfin id c hf; omega

theorem insert_getElem?_lt {db : Std.HashMap Nat FConstr} {k id : Nat} (c : FConstr)
    (h : id < k) : (db.insert k c)[id]? = db[id]? := by
  rw [Std.HashMap.getElem?_insert]
  have : (k == id) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [this, Bool.false_eq_true, ite_false]

theorem foldl_erase_getElem?_lt {b id : Nat} (hid : id < b) :
    ∀ (ids : List Nat) (db : Std.HashMap Nat FConstr), (ids.all fun x => decide (b ≤ x)) = true →
      (ids.foldl (fun db i => db.erase i) db)[id]? = db[id]?
  | [], _, _ => rfl
  | i :: is, db, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.foldl_cons, foldl_erase_getElem?_lt hid is _ h.2, Std.HashMap.getElem?_erase]
    have : (i == id) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [this, Bool.false_eq_true, ite_false]

theorem all_isLStep_of_forbidden {steps : Array PBCatcher.ProofStep}
    (h : ¬ steps.any innerStepForbidden = true) : steps.toList.all isLStep = true := by
  rw [← Array.any_toList] at h
  rw [List.all_eq_true]
  intro x hx
  cases hl : isLStep x with
  | true => rfl
  | false =>
    exact absurd (List.any_eq_true.mpr ⟨x, hx, by simp only [innerStepForbidden, hl,
      Bool.not_false]⟩) h

theorem all_toList_of_all {steps : Array PBCatcher.ProofStep} {p : PBCatcher.ProofStep → Bool}
    (h : steps.all p = true) : steps.toList.all p = true := by
  rw [Array.all_toList]; exact h

/-- **Frame of a subproof.** A run of the fast step loop on subproof steps
(`isLStep`) does not lower the id counter; when every step passes
`frameStep b` for some `b` not above the counter, the run leaves the
constraints with ids below `b` unchanged. -/
theorem execFStepsFuel_frame : ∀ (fuel : Nat) (s : FBoolCheckState)
    (steps : List PBCatcher.ProofStep) (s' : FBoolCheckState),
    steps.all isLStep = true → execFStepsFuel fuel s steps = some s' →
    s.nextId ≤ s'.nextId ∧ ∀ b, b ≤ s.nextId → steps.all (frameStep b) = true →
      ∀ id, id < b → s'.db[id]? = s.db[id]? := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ihf =>
  intro s steps
  induction steps generalizing s with
  | nil =>
    intro s' _ h
    rw [execFStepsFuel.eq_def] at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨Nat.le_refl _, fun _ _ _ _ _ => rfl⟩
  | cons step rest ih =>
    intro s' hl h
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [execFStepsFuel.eq_def] at h
    dsimp only at h
    split at h
    · rename_i s1 hs1
      have hstep : s.nextId ≤ s1.nextId ∧ ∀ b, b ≤ s.nextId → frameStep b step = true →
          ∀ id, id < b → s1.db[id]? = s.db[id]? := by
        clear h ih
        have hls := hl.1
        cases step
        all_goals first
          | (simp only [isLStep, Bool.false_eq_true] at hls; done)
          | skip
        case pol ops =>
          dsimp only at hs1
          split at hs1
          · simp only [Option.some.injEq] at hs1
            subst hs1
            exact ⟨Nat.le_succ _, fun b hb _ id hid => insert_getElem?_lt _ (by omega)⟩
          · simp at hs1
        case rup constr hints =>
          dsimp only at hs1
          split at hs1
          · split at hs1
            · simp at hs1
            · simp only [Option.some.injEq] at hs1
              subst hs1
              exact ⟨Nat.le_succ _, fun b hb _ id hid => insert_getElem?_lt _ (by omega)⟩
          · simp at hs1
        case ia constr premise =>
          dsimp only at hs1
          repeat' (first | (split at hs1) | (dsimp only at hs1))
          all_goals first
            | (simp at hs1; done)
            | (simp only [Option.some.injEq] at hs1
               subst hs1
               exact ⟨Nat.le_succ _, fun b hb _ id hid => insert_getElem?_lt _ (by omega)⟩)
        case deld ids =>
          dsimp only at hs1
          split at hs1
          · simp at hs1
          · simp only [Option.some.injEq] at hs1
            subst hs1
            refine ⟨Nat.le_refl _, fun b _ hfs id hid => ?_⟩
            simp only [frameStep] at hfs
            exact foldl_erase_getElem?_lt hid ids _ hfs
        case pbc constr innerSteps resultId =>
          dsimp only at hs1
          split at hs1
          · simp at hs1
          rename_i hforb
          have hinner := all_isLStep_of_forbidden hforb
          split at hs1
          · simp at hs1
          rename_i n
          split at hs1
          · rename_i pbConstr _
            split at hs1
            · simp at hs1
            split at hs1
            · -- the subproof on the database itself
              rename_i hall
              split at hs1
              · rename_i finalSub hfin
                obtain ⟨hm, hfr⟩ := ihf n (Nat.lt_succ_self n) _ _ _ hinner hfin
                simp only at hm
                split at hs1
                · split at hs1
                  · simp at hs1
                  · simp only [Option.some.injEq] at hs1
                    subst hs1
                    refine ⟨by simp only; omega, fun b hb _ id hid => ?_⟩
                    simp only
                    rw [insert_getElem?_lt _ (by omega), eraseIds_getElem?]
                    have hn : ¬ (s.nextId ≤ id ∧ id < s.nextId + (finalSub.nextId - s.nextId)) := by
                      omega
                    simp only [hn, ite_false]
                    rw [hfr s.nextId (by simp only; omega) (all_toList_of_all hall) id (by omega)]
                    simp only
                    exact insert_getElem?_lt _ (by omega)
                · simp at hs1
              · simp at hs1
            · -- the subproof on a copy
              split at hs1
              · rename_i finalSub hfin
                obtain ⟨hm, _⟩ := ihf n (Nat.lt_succ_self n) _ _ _ hinner hfin
                simp only at hm
                split at hs1
                · split at hs1
                  · simp at hs1
                  · simp only [Option.some.injEq] at hs1
                    subst hs1
                    exact ⟨by simp only; omega, fun b hb _ id hid =>
                      insert_getElem?_lt _ (by omega)⟩
                · simp at hs1
              · simp at hs1
          · simp at hs1
      obtain ⟨hr1, hr2⟩ := ih s1 s' hl.2 h
      refine ⟨Nat.le_trans hstep.1 hr1, fun b hb hall id hid => ?_⟩
      simp only [List.all_cons, Bool.and_eq_true] at hall
      rw [hr2 b (Nat.le_trans hb hstep.1) hall.2 id hid, hstep.2 b hb hall.1 id hid]
    · simp at h

/-- The step executor leaves the constraints with ids below `b` unchanged on
subproof steps that pass `frameStep b` (`execFStepsFuel_frame`). -/
def ExecFrame (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState) :
    Prop :=
  ∀ s steps s', steps.all isLStep = true → execFn s steps = some s' →
    ∀ b, b ≤ s.nextId → steps.all (frameStep b) = true →
      ∀ id, id < b → s'.db[id]? = s.db[id]?

theorem execFStepsFuel_execFrame (fuel : Nat) : ExecFrame (execFStepsFuel fuel) :=
  fun s steps s' hl h => (execFStepsFuel_frame fuel s steps s' hl h).2

theorem insertAllF_getElem?_lt : ∀ (cs : List Constr) (db : Std.HashMap Nat FConstr) (i id : Nat),
    id < i → (insertAllF db i cs)[id]? = db[id]?
  | [], _, _, _, _ => rfl
  | c :: cs, db, i, id, h => by
    rw [insertAllF, insertAllF_getElem?_lt cs _ (i + 1) id (by omega), insert_getElem?_lt _ h]

theorem eraseIds_frame {fin st : Std.HashMap Nat FConstr} {n0 f id : Nat}
    (hfr : ∀ id, id < n0 → fin[id]? = st[id]?) (hid : id < n0) :
    (eraseIds fin n0 (f - n0))[id]? = st[id]? := by
  rw [eraseIds_getElem?]
  have : ¬ (n0 ≤ id ∧ id < n0 + (f - n0)) := by omega
  simp only [this, ite_false]
  exact hfr id hid

/-- **Frame of the items of a scope.** `processFGoalItems` leaves the
constraints with ids below `b` unchanged when every item passes
`frameItem b`: a proof goal restores the database (on a copy, or by
`eraseIds`), a step passes `frameStep b`. -/
theorem processFGoalItems_frame
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (goalOf : String → Option Constr)
    (strictId : String → Bool) (strictPrem : List Constr) (cur : Option PBCatcher.ScopeKind) :
    ∀ (items : List PBCatcher.ProofStep) st proved contras fin proved' contras',
      processFGoalItems execFn goalOf strictId strictPrem cur st items proved contras =
        some (fin, proved', contras') →
      ∀ b, b ≤ st.nextId → items.all (frameItem b) = true →
        ∀ id, id < b → fin.db[id]? = st.db[id]? := by
  intro items
  induction items with
  | nil =>
    intro st proved contras fin proved' contras' h _ _ _ _ _
    simp only [processFGoalItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | cons item rest ih =>
    intro st proved contras fin proved' contras' h b hb hall id hid
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold processFGoalItems at h
    (try simp only at h); split at h
    · (try simp only at h); split at h
      · simp at h
      · rename_i hforb
        have hls := all_isLStep_of_forbidden hforb
        (try simp only at h); split at h
        · (try simp only at h)
          split at h
          · -- strict goal on the database itself
            rename_i hall2
            (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              have h2 := hfr _ _ _ hls hfin st.nextId (by simp only; omega)
                (all_toList_of_all hall2)
              have hmo := hm _ _ _ hfin
              simp only at h2 hmo
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · rw [ih _ _ _ _ _ _ h b (by simp only; omega) hall.2 id hid]
                  exact eraseIds_frame (fun id hid' => by
                    rw [h2 id hid']; exact insertAllF_getElem?_lt _ _ _ _ hid') (by omega)
                · simp at h
              · simp at h
          · -- strict goal on a copy
            (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              have hmo := hm _ _ _ hfin
              simp only at hmo
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · exact ih _ _ _ _ _ _ h b (by simp only; omega) hall.2 id hid
                · simp at h
              · simp at h
        · (try simp only at h); split at h
          · simp at h
          · (try simp only at h)
            split at h
            · -- goal on the database itself
              rename_i hall2
              (try simp only at h); split at h
              · simp at h
              · rename_i fin0 hfin
                have h2 := hfr _ _ _ hls hfin st.nextId (by simp only; omega)
                  (all_toList_of_all hall2)
                have hmo := hm _ _ _ hfin
                simp only at h2 hmo
                (try simp only at h); split at h
                · (try simp only at h); split at h
                  · rw [ih _ _ _ _ _ _ h b (by simp only; omega) hall.2 id hid]
                    exact eraseIds_frame (fun id hid' => by
                      rw [h2 id hid']; exact insert_getElem?_lt _ hid') (by omega)
                  · simp at h
                · simp at h
            · -- goal on a copy
              (try simp only at h); split at h
              · simp at h
              · rename_i fin0 hfin
                have hmo := hm _ _ _ hfin
                simp only at hmo
                (try simp only at h); split at h
                · (try simp only at h); split at h
                  · exact ih _ _ _ _ _ _ h b (by simp only; omega) hall.2 id hid
                  · simp at h
                · simp at h
    · (try simp only at h); split at h
      · (try simp only at h); split at h
        · rename_i hls1 _ st' hst'
          have hfs : frameStep b item = true := by
            have := hall.1
            cases item <;> simp_all [frameItem, isLStep]
          have hl1 : [item].all isLStep = true := by
            simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hls1
          have hf1 : [item].all (frameStep b) = true := by
            simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hfs
          have h1 := hfr _ [item] _ hl1 hst' b hb hf1 id hid
          rw [ih _ _ _ _ _ _ h b (Nat.le_trans hb (hm _ _ _ hst')) hall.2 id hid, h1]
        · simp at h
      · simp at h

/-! ### Every id of the database is below the id counter

`DbLt` is the first field of the index invariant (`IdxInvC.db_lt`). Subproof
runs preserve it (`execFStepsFuel_dbLt` and the driver lemmas below); with
the frame lemmas it gives the restoration of the database after a `red`/`dom`
subproof on the database itself (`checkFRedundance_spec` and the others). -/

/-- Every id of the database of `s` is below the id counter. -/
def DbLt (s : FBoolCheckState) : Prop := ∀ (id : Nat) c, s.db[id]? = some c → id < s.nextId

theorem DbLt.insert_at {s : FBoolCheckState} (h : DbLt s) {k : Nat} (hk : s.nextId ≤ k)
    (c : FConstr) : DbLt { s with db := s.db.insert k c, nextId := k + 1 } := by
  intro id c' hc
  simp only at hc ⊢
  rw [Std.HashMap.getElem?_insert] at hc
  split at hc
  · rename_i he; simp only [beq_iff_eq] at he; omega
  · have := h id c' hc; omega

theorem DbLt.insertAll {s : FBoolCheckState} (h : DbLt s) (cs : List Constr) :
    DbLt { s with db := insertAllF s.db s.nextId cs, nextId := s.nextId + cs.length } := by
  intro id c hc
  simp only at hc ⊢
  rcases insertAllF_some cs s.db s.nextId id c hc with h1 | h1
  · exact h1
  · have := h id c h1; omega
where
  insertAllF_some : ∀ (cs : List Constr) (db : Std.HashMap Nat FConstr) (i id : Nat) (c : FConstr),
      (insertAllF db i cs)[id]? = some c → id < i + cs.length ∨ db[id]? = some c
    | [], _, _, _, _, h => Or.inr h
    | _ :: cs, db, i, id, c, h => by
      rw [insertAllF] at h
      rcases insertAllF_some cs _ (i + 1) id c h with h1 | h1
      · left; simp only [List.length_cons]; omega
      · rw [Std.HashMap.getElem?_insert] at h1
        split at h1
        · rename_i he; simp only [beq_iff_eq] at he; left; simp only [List.length_cons]; omega
        · exact Or.inr h1

theorem eraseIds_some {db : Std.HashMap Nat FConstr} {lo k id : Nat} {c : FConstr}
    (h : (eraseIds db lo k)[id]? = some c) : db[id]? = some c := by
  rw [eraseIds_getElem?] at h
  split at h
  · simp at h
  · exact h

theorem DbLt.restore {s fin : FBoolCheckState} (hfin : DbLt fin) (n0 : Nat) :
    DbLt { s with db := eraseIds fin.db n0 (fin.nextId - n0), nextId := fin.nextId } :=
  fun id c hc => hfin id c (eraseIds_some hc)

/-- **Subproof runs keep every id below the id counter.** -/
theorem execFStepsFuel_dbLt : ∀ (fuel : Nat) (s : FBoolCheckState)
    (steps : List PBCatcher.ProofStep) (s' : FBoolCheckState),
    steps.all isLStep = true → execFStepsFuel fuel s steps = some s' → DbLt s → DbLt s' := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ihf =>
  intro s steps
  induction steps generalizing s with
  | nil =>
    intro s' _ h hs
    rw [execFStepsFuel.eq_def] at h
    simp only [Option.some.injEq] at h
    subst h
    exact hs
  | cons step rest ih =>
    intro s' hl h hs
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [execFStepsFuel.eq_def] at h
    dsimp only at h
    split at h
    · rename_i s1 hs1
      refine ih s1 s' hl.2 h ?_
      clear h ih
      have hls := hl.1
      cases step
      all_goals first
        | (simp only [isLStep, Bool.false_eq_true] at hls; done)
        | skip
      case pol ops =>
        dsimp only at hs1
        split at hs1
        · simp only [Option.some.injEq] at hs1
          subst hs1
          exact hs.insert_at (Nat.le_refl _) _
        · simp at hs1
      case rup constr hints =>
        dsimp only at hs1
        split at hs1
        · split at hs1
          · simp at hs1
          · simp only [Option.some.injEq] at hs1
            subst hs1
            exact hs.insert_at (Nat.le_refl _) _
        · simp at hs1
      case ia constr premise =>
        dsimp only at hs1
        repeat' (first | (split at hs1) | (dsimp only at hs1))
        all_goals first
          | (simp at hs1; done)
          | (simp only [Option.some.injEq] at hs1
             subst hs1
             exact hs.insert_at (Nat.le_refl _) _)
      case deld ids =>
        dsimp only at hs1
        split at hs1
        · simp at hs1
        · simp only [Option.some.injEq] at hs1
          subst hs1
          intro id c hc
          exact hs id c (SubMap.foldl_erase ids s.db id c hc)
      case pbc constr innerSteps resultId =>
        dsimp only at hs1
        split at hs1
        · simp at hs1
        rename_i hforb
        have hinner := all_isLStep_of_forbidden hforb
        split at hs1
        · simp at hs1
        rename_i n
        split at hs1
        · split at hs1
          · simp at hs1
          split at hs1
          · -- the subproof on the database itself
            split at hs1
            · rename_i finalSub hfin
              have hdb := ihf n (Nat.lt_succ_self n) _ _ _ hinner hfin (hs.insert_at (Nat.le_refl _) _)
              split at hs1
              · split at hs1
                · simp at hs1
                · simp only [Option.some.injEq] at hs1
                  subst hs1
                  intro id c hc
                  simp only at hc ⊢
                  rw [Std.HashMap.getElem?_insert] at hc
                  split at hc
                  · rename_i he; simp only [beq_iff_eq] at he; omega
                  · have := hdb id c (eraseIds_some hc); omega
              · simp at hs1
            · simp at hs1
          · -- the subproof on a copy
            split at hs1
            · rename_i finalSub hfin
              have hm := (execFStepsFuel_frame n _ _ _ hinner hfin).1
              simp only at hm
              split at hs1
              · split at hs1
                · simp at hs1
                · simp only [Option.some.injEq] at hs1
                  subst hs1
                  exact hs.insert_at (by omega) _
              · simp at hs1
            · simp at hs1
        · simp at hs1
    · simp at h

/-- The step executor keeps every id below the id counter on subproof steps
(`execFStepsFuel_dbLt`). -/
def ExecDbLt (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState) :
    Prop :=
  ∀ s steps s', steps.all isLStep = true → execFn s steps = some s' → DbLt s → DbLt s'

theorem execFStepsFuel_execDbLt (fuel : Nat) : ExecDbLt (execFStepsFuel fuel) :=
  execFStepsFuel_dbLt fuel

theorem DbLt.bump {s : FBoolCheckState} (h : DbLt s) {n : Nat} (hn : s.nextId ≤ n) :
    DbLt { s with nextId := n } := fun id c hc => Nat.lt_of_lt_of_le (h id c hc) hn

/-- **Frame of the items of a `red` subproof** (as `processFGoalItems_frame`). -/
theorem processFRedItems_frame
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (goalOf : String → Option Constr) :
    ∀ (items : List PBCatcher.ProofStep) st proved fin proved',
      processFRedItems execFn goalOf st items proved = some (fin, proved') →
      ∀ b, b ≤ st.nextId → items.all (frameItem b) = true →
        ∀ id, id < b → fin.db[id]? = st.db[id]? := by
  intro items
  induction items with
  | nil =>
    intro st proved fin proved' h _ _ _ _ _
    simp only [processFRedItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | cons item rest ih =>
    intro st proved fin proved' h b hb hall id hid
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold processFRedItems at h
    (try simp only at h); split at h
    · (try simp only at h); split at h
      · simp at h
      · rename_i hforb
        have hls := all_isLStep_of_forbidden hforb
        (try simp only at h); split at h
        · simp at h
        · (try simp only at h)
          split at h
          · -- goal on the database itself
            rename_i hall2
            (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              have h2 := hfr _ _ _ hls hfin st.nextId (by simp only; omega)
                (all_toList_of_all hall2)
              have hmo := hm _ _ _ hfin
              simp only at h2 hmo
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · rw [ih _ _ _ _ h b (by simp only; omega) hall.2 id hid]
                  exact eraseIds_frame (fun id hid' => by
                    rw [h2 id hid']; exact insert_getElem?_lt _ hid') (by omega)
                · simp at h
              · simp at h
          · -- goal on a copy
            (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              have hmo := hm _ _ _ hfin
              simp only at hmo
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · exact ih _ _ _ _ h b (by simp only; omega) hall.2 id hid
                · simp at h
              · simp at h
    · (try simp only at h); split at h
      · (try simp only at h); split at h
        · rename_i hls1 _ st' hst'
          have hfs : frameStep b item = true := by
            have := hall.1
            cases item <;> simp_all [frameItem, isLStep]
          have hl1 : [item].all isLStep = true := by
            simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hls1
          have hf1 : [item].all (frameStep b) = true := by
            simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hfs
          have h1 := hfr _ [item] _ hl1 hst' b hb hf1 id hid
          rw [ih _ _ _ _ h b (Nat.le_trans hb (hm _ _ _ hst')) hall.2 id hid, h1]
        · simp at h
      · simp at h

theorem processFRedItems_dbLt
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hdb : ExecDbLt execFn) (goalOf : String → Option Constr) :
    ∀ (items : List PBCatcher.ProofStep) st proved fin proved',
      processFRedItems execFn goalOf st items proved = some (fin, proved') →
      DbLt st → DbLt fin := by
  intro items
  induction items with
  | nil =>
    intro st proved fin proved' h hs
    simp only [processFRedItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hs
  | cons item rest ih =>
    intro st proved fin proved' h hs
    unfold processFRedItems at h
    (try simp only at h); split at h
    · (try simp only at h); split at h
      · simp at h
      · rename_i hforb
        have hls := all_isLStep_of_forbidden hforb
        (try simp only at h); split at h
        · simp at h
        · (try simp only at h)
          split at h
          · (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              have h2 := hdb _ _ _ hls hfin (hs.insert_at (Nat.le_refl _) _)
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · exact ih _ _ _ _ h (DbLt.restore h2 _)
                · simp at h
              · simp at h
          · (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              have hmo := hm _ _ _ hfin
              simp only at hmo
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · exact ih _ _ _ _ h (hs.bump (by omega))
                · simp at h
              · simp at h
    · (try simp only at h); split at h
      · (try simp only at h); split at h
        · rename_i hls1 _ st' hst'
          have hl1 : [item].all isLStep = true := by
            simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hls1
          exact ih _ _ _ _ h (hdb _ [item] _ hl1 hst' hs)
        · simp at h
      · simp at h

theorem processFGoalItems_dbLt
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hdb : ExecDbLt execFn) (goalOf : String → Option Constr)
    (strictId : String → Bool) (strictPrem : List Constr) (cur : Option PBCatcher.ScopeKind) :
    ∀ (items : List PBCatcher.ProofStep) st proved contras fin proved' contras',
      processFGoalItems execFn goalOf strictId strictPrem cur st items proved contras =
        some (fin, proved', contras') →
      DbLt st → DbLt fin := by
  intro items
  induction items with
  | nil =>
    intro st proved contras fin proved' contras' h hs
    simp only [processFGoalItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hs
  | cons item rest ih =>
    intro st proved contras fin proved' contras' h hs
    unfold processFGoalItems at h
    (try simp only at h); split at h
    · (try simp only at h); split at h
      · simp at h
      · rename_i hforb
        have hls := all_isLStep_of_forbidden hforb
        (try simp only at h); split at h
        · (try simp only at h)
          split at h
          · (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              have h2 := hdb _ _ _ hls hfin (hs.insertAll strictPrem)
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · exact ih _ _ _ _ _ _ h (DbLt.restore h2 _)
                · simp at h
              · simp at h
          · (try simp only at h); split at h
            · simp at h
            · rename_i fin0 hfin
              have hmo := hm _ _ _ hfin
              simp only at hmo
              (try simp only at h); split at h
              · (try simp only at h); split at h
                · exact ih _ _ _ _ _ _ h (hs.bump (by omega))
                · simp at h
              · simp at h
        · (try simp only at h); split at h
          · simp at h
          · (try simp only at h)
            split at h
            · (try simp only at h); split at h
              · simp at h
              · rename_i fin0 hfin
                have h2 := hdb _ _ _ hls hfin (hs.insert_at (Nat.le_refl _) _)
                (try simp only at h); split at h
                · (try simp only at h); split at h
                  · exact ih _ _ _ _ _ _ h (DbLt.restore h2 _)
                  · simp at h
                · simp at h
            · (try simp only at h); split at h
              · simp at h
              · rename_i fin0 hfin
                have hmo := hm _ _ _ hfin
                simp only at hmo
                (try simp only at h); split at h
                · (try simp only at h); split at h
                  · exact ih _ _ _ _ _ _ h (hs.bump (by omega))
                  · simp at h
                · simp at h
    · (try simp only at h); split at h
      · (try simp only at h); split at h
        · rename_i hls1 _ st' hst'
          have hl1 : [item].all isLStep = true := by
            simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hls1
          exact ih _ _ _ _ _ _ h (hdb _ [item] _ hl1 hst' hs)
        · simp at h
      · simp at h

/-- **Frame of the items of a subproof with scopes.** -/
theorem processFScopedItems_frame
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (goalOf : String → Option Constr)
    (strictId : String → Bool) (strictPrem : List Constr)
    (scopePrem : PBCatcher.ScopeKind → Option (List Constr)) :
    ∀ (items : List PBCatcher.ProofStep) st proved contras fin proved' contras',
      processFScopedItems execFn goalOf strictId strictPrem scopePrem st items proved contras =
        some (fin, proved', contras') →
      ∀ b, b ≤ st.nextId → items.all (frameScoped b) = true →
        ∀ id, id < b → fin.db[id]? = st.db[id]? := by
  intro items
  induction items with
  | nil =>
    intro st proved contras fin proved' contras' h _ _ _ _ _
    simp only [processFScopedItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | cons item rest ih =>
    intro st proved contras fin proved' contras' h b hb hall id hid
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold processFScopedItems at h
    (try simp only at h); split at h
    · (try simp only at h); split at h
      · simp at h
      · (try simp only at h)
        split at h
        · -- scope on the database itself
          rename_i hall2
          (try simp only at h); split at h
          · simp at h
          · rename_i fin0 p0 c0 hfin
            have hmo := processFGoalItems_mono execFn hm goalOf strictId strictPrem _ _ _ _ _ _ _ _
              hfin
            have h2 := processFGoalItems_frame execFn hm hfr goalOf strictId strictPrem _ _ _ _ _ _ _
              _ hfin st.nextId (by simp only; omega) (all_toList_of_all hall2)
            simp only at hmo h2
            rw [ih _ _ _ _ _ _ h b (by simp only; omega) hall.2 id hid]
            exact eraseIds_frame (fun id hid' => by
              rw [h2 id hid']; exact insertAllF_getElem?_lt _ _ _ _ hid') (by omega)
        · -- scope on a copy
          (try simp only at h); split at h
          · simp at h
          · rename_i fin0 p0 c0 hfin
            have hmo := processFGoalItems_mono execFn hm goalOf strictId strictPrem _ _ _ _ _ _ _ _
              hfin
            simp only at hmo
            exact ih _ _ _ _ _ _ h b (by simp only; omega) hall.2 id hid
    · (try simp only at h); split at h
      · simp at h
      · rename_i hnot st' p0 c0 hst'
        have hfi : [item].all (frameItem b) = true := by
          have := hall.1
          simp only [List.all_cons, List.all_nil, Bool.and_true]
          cases item <;> simp_all [frameScoped]
        have hmo := processFGoalItems_mono execFn hm goalOf strictId strictPrem _ _ _ _ _ _ _ _ hst'
        rw [ih _ _ _ _ _ _ h b (Nat.le_trans hb hmo) hall.2 id hid,
          processFGoalItems_frame execFn hm hfr goalOf strictId strictPrem _ _ _ _ _ _ _ _ hst' b hb
            hfi id hid]

theorem processFScopedItems_dbLt
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hdb : ExecDbLt execFn) (goalOf : String → Option Constr)
    (strictId : String → Bool) (strictPrem : List Constr)
    (scopePrem : PBCatcher.ScopeKind → Option (List Constr)) :
    ∀ (items : List PBCatcher.ProofStep) st proved contras fin proved' contras',
      processFScopedItems execFn goalOf strictId strictPrem scopePrem st items proved contras =
        some (fin, proved', contras') →
      DbLt st → DbLt fin := by
  intro items
  induction items with
  | nil =>
    intro st proved contras fin proved' contras' h hs
    simp only [processFScopedItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hs
  | cons item rest ih =>
    intro st proved contras fin proved' contras' h hs
    unfold processFScopedItems at h
    (try simp only at h); split at h
    · (try simp only at h); split at h
      · simp at h
      · (try simp only at h)
        split at h
        · (try simp only at h); split at h
          · simp at h
          · rename_i fin0 p0 c0 hfin
            have h2 := processFGoalItems_dbLt execFn hm hdb goalOf strictId strictPrem _ _ _ _ _ _ _ _
              hfin (hs.insertAll _)
            exact ih _ _ _ _ _ _ h (DbLt.restore h2 _)
        · (try simp only at h); split at h
          · simp at h
          · rename_i fin0 p0 c0 hfin
            have hmo := processFGoalItems_mono execFn hm goalOf strictId strictPrem _ _ _ _ _ _ _ _
              hfin
            simp only at hmo
            exact ih _ _ _ _ _ _ h (hs.bump (by omega))
    · (try simp only at h); split at h
      · simp at h
      · rename_i hnot st' p0 c0 hst'
        exact ih _ _ _ _ _ _ h
          (processFGoalItems_dbLt execFn hm hdb goalOf strictId strictPrem _ _ _ _ _ _ _ _ hst' hs)

/-! ### Specs of the redundance and dominance checks -/

/-- Result of a `red`/`dom` check: the id after the subproof is above the id
counter, and the returned database agrees id by id with the database of the
state when every id of it is below the counter. -/
def RedSpec (st0 : FBoolCheckState) (r : Nat × Std.HashMap Nat FConstr) : Prop :=
  st0.nextId < r.1 ∧ (DbLt st0 → ∀ id : Nat, r.2[id]? = st0.db[id]?)

theorem ite_some_eq' {c : Prop} [Decidable c] {α : Type} {x r : α}
    (h : (if c then some x else none) = some r) : x = r := by
  split at h <;> simp_all

/-- The database restored after a check on the database itself. -/
theorem RedSpec.restore {st0 fin : FBoolCheckState} (hlt : st0.nextId < fin.nextId)
    (hfr : ∀ id, id < st0.nextId → fin.db[id]? = st0.db[id]?) (hdb : DbLt st0 → DbLt fin) :
    RedSpec st0 (fin.nextId, eraseIds fin.db st0.nextId (fin.nextId - st0.nextId)) :=
  ⟨hlt, fun hs => eraseIds_restore hfr hs (hdb hs)⟩

theorem checkFRedundance_spec
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (hdb : ExecDbLt execFn)
    (st0 : FBoolCheckState) (goalOk : Nat → Bool) (subst : List (Nat × Sat.PB.SubstVal))
    (C : Constr) (items : List PBCatcher.ProofStep) (qedHint : Option Nat)
    (r : Nat × Std.HashMap Nat FConstr)
    (h : checkFRedundance execFn st0 goalOk subst C items qedHint = some r) : RedSpec st0 r := by
  unfold checkFRedundance at h
  dsimp only at h
  split at h
  · rename_i hall
    revert h
    generalize hp : processFRedItems _ _ _ _ _ = P
    intro h
    rcases P with _ | ⟨fin, proved⟩
    · simp at h
    · have h1 := processFRedItems_mono execFn hm _ _ _ _ _ _ hp
      have h2 := processFRedItems_frame execFn hm hfr _ _ _ _ _ _ hp st0.nextId
        (by simp only; omega) hall
      have h3 := processFRedItems_dbLt execFn hm hdb _ _ _ _ _ _ hp
      simp only at h1 h2 h3
      have hR : RedSpec st0 (fin.nextId, eraseIds fin.db st0.nextId (fin.nextId - st0.nextId)) :=
        RedSpec.restore (by omega)
          (fun id hid => by rw [h2 id hid]; exact insert_getElem?_lt _ hid)
          (fun hs => h3 (hs.insert_at (Nat.le_refl _) _))
      simp only at h
      repeat' (first | (split at h) | (dsimp only at h))
      all_goals first
        | (simp at h; done)
        | (simp only [Option.some.injEq] at h; subst h; exact hR)
  · revert h
    generalize hp : processFRedItems _ _ _ _ _ = P
    intro h
    rcases P with _ | ⟨fin, proved⟩
    · simp at h
    · have h1 := processFRedItems_mono execFn hm _ _ _ _ _ _ hp
      simp only at h1
      dsimp only at h
      have hr := ite_some_eq' h
      subst hr
      exact ⟨by simp only; omega, fun _ _ => rfl⟩

theorem checkFRedOrder_spec
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (hdb : ExecDbLt execFn)
    (st0 : FBoolCheckState) (O : Sat.PB.Dominance.OrderData) (z : List Sat.PB.Literal)
    (fresh : Bool) (goalOk : Nat → Bool) (subst : List (Nat × Sat.PB.SubstVal))
    (C : Constr) (items : List PBCatcher.ProofStep) (qedHint : Option Nat)
    (r : Nat × Std.HashMap Nat FConstr)
    (h : checkFRedOrder execFn st0 O z fresh goalOk subst C items qedHint = some r) :
    RedSpec st0 r := by
  unfold checkFRedOrder at h
  split at h
  · simp at h
  dsimp only at h
  split at h
  · rename_i hall
    revert h
    generalize hp : processFScopedItems _ _ _ _ _ _ _ _ _ = P
    intro h
    rcases P with _ | ⟨fin, proved, contras⟩
    · simp at h
    · have h1 := processFScopedItems_mono execFn hm _ _ _ _ _ _ _ _ _ _ _ hp
      have h2 := processFScopedItems_frame execFn hm hfr _ _ _ _ _ _ _ _ _ _ _ hp st0.nextId
        (by simp only; omega) hall
      have h3 := processFScopedItems_dbLt execFn hm hdb _ _ _ _ _ _ _ _ _ _ _ hp
      simp only at h1 h2 h3
      have hR : RedSpec st0 (fin.nextId, eraseIds fin.db st0.nextId (fin.nextId - st0.nextId)) :=
        RedSpec.restore (by omega)
          (fun id hid => by rw [h2 id hid]; exact insert_getElem?_lt _ hid)
          (fun hs => h3 (hs.insert_at (Nat.le_refl _) _))
      simp only at h
      repeat' (first | (split at h) | (dsimp only at h))
      all_goals first
        | (simp at h; done)
        | (simp only [Option.some.injEq] at h; subst h; exact hR)
  · revert h
    generalize hp : processFScopedItems _ _ _ _ _ _ _ _ _ = P
    intro h
    rcases P with _ | ⟨fin, proved, contras⟩
    · simp at h
    · have h1 := processFScopedItems_mono execFn hm _ _ _ _ _ _ _ _ _ _ _ hp
      simp only at h1
      dsimp only at h
      have hr := ite_some_eq' h
      subst hr
      exact ⟨by simp only; omega, fun _ _ => rfl⟩

theorem checkFRedAny_spec
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (hdb : ExecDbLt execFn)
    (st0 : FBoolCheckState) (ord : Option (Sat.PB.Dominance.OrderData × List Sat.PB.Literal))
    (freshDb : Option (Std.HashMap Nat FConstr)) (goalOk : Nat → Bool)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr)
    (items : List PBCatcher.ProofStep) (qedHint : Option Nat) (r : Nat × Std.HashMap Nat FConstr)
    (h : checkFRedAny execFn st0 ord freshDb goalOk subst C items qedHint = some r) :
    RedSpec st0 r := by
  unfold checkFRedAny at h
  split at h
  · exact checkFRedundance_spec execFn hm hfr hdb _ _ _ _ _ _ _ h
  · exact checkFRedOrder_spec execFn hm hfr hdb _ _ _ _ _ _ _ _ _ _ h

theorem checkFDominance_spec
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (hdb : ExecDbLt execFn)
    (st0 : FBoolCheckState) (O : Sat.PB.Dominance.OrderData) (z : List Sat.PB.Literal)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr)
    (items : List PBCatcher.ProofStep) (qedHint : Option Nat) (r : Nat × Std.HashMap Nat FConstr)
    (h : checkFDominance execFn st0 O z subst C items qedHint = some r) : RedSpec st0 r := by
  unfold checkFDominance at h
  dsimp only at h
  split at h
  · rename_i hall
    revert h
    generalize hp : processFScopedItems _ _ _ _ _ _ _ _ _ = P
    intro h
    rcases P with _ | ⟨fin, proved, contras⟩
    · simp at h
    · have h1 := processFScopedItems_mono execFn hm _ _ _ _ _ _ _ _ _ _ _ hp
      have h2 := processFScopedItems_frame execFn hm hfr _ _ _ _ _ _ _ _ _ _ _ hp st0.nextId
        (by simp only; omega) hall
      have h3 := processFScopedItems_dbLt execFn hm hdb _ _ _ _ _ _ _ _ _ _ _ hp
      simp only at h1 h2 h3
      have hR : RedSpec st0 (fin.nextId, eraseIds fin.db st0.nextId (fin.nextId - st0.nextId)) :=
        RedSpec.restore (by omega)
          (fun id hid => by rw [h2 id hid]; exact insert_getElem?_lt _ hid)
          (fun hs => h3 (hs.insert_at (Nat.le_refl _) _))
      simp only at h
      repeat' (first | (split at h) | (dsimp only at h))
      all_goals first
        | (simp at h; done)
        | (simp only [Option.some.injEq] at h; subst h; exact hR)
  · revert h
    generalize hp : processFScopedItems _ _ _ _ _ _ _ _ _ = P
    intro h
    rcases P with _ | ⟨fin, proved, contras⟩
    · simp at h
    · have h1 := processFScopedItems_mono execFn hm _ _ _ _ _ _ _ _ _ _ _ hp
      simp only at h1
      dsimp only at h
      have hr := ite_some_eq' h
      subst hr
      exact ⟨by simp only; omega, fun _ _ => rfl⟩

/-- Spec of a fast step: the id counter does not decrease and the index
invariant is preserved. -/
def StepSpec (s s' : FBoolCheckState) : Prop := s.nextId ≤ s'.nextId ∧ (IdxInv s → IdxInv s')

theorem StepSpec.refl (s : FBoolCheckState) : StepSpec s s := ⟨Nat.le_refl _, id⟩

theorem StepSpec.trans {s1 s2 s3 : FBoolCheckState} (h1 : StepSpec s1 s2) (h2 : StepSpec s2 s3) :
    StepSpec s1 s3 := ⟨Nat.le_trans h1.1 h2.1, fun h => h2.2 (h1.2 h)⟩

/-- Insertion of the derived constraint after a subproof that consumed ids
up to `fid`. -/
theorem StepSpec.insert_after {st : FBoolCheckState} {fid : Nat} (hlt : st.nextId < fid)
    (c : FConstr) (s' : FBoolCheckState) (h1 : s'.db = st.db.insert fid c)
    (h2 : s'.nextId = fid + 1) (h3 : s'.occIdx = st.occIdx) (h4 : s'.normIdx = st.normIdx)
    (h5 : s'.idxUpTo = st.idxUpTo) : StepSpec st s' :=
  ⟨by omega, fun h => IdxInv.of_fields (IdxInvC.insert h c (Nat.le_of_lt hlt) (Nat.lt_succ_self _))
    s' h1 h2 h3 h4 h5⟩

/-- A database that agrees id by id with the database of a state satisfying
the invariant can replace it. -/
theorem SubMap.of_eq {m1 m2 : Std.HashMap Nat FConstr} (h : ∀ id : Nat, m1[id]? = m2[id]?) :
    SubMap m1 m2 := fun id c hc => by rw [← h id]; exact hc

/-- The `pbc` step whose subproof ran on the database itself (`frameStep`):
after the erasure of the subproof's ids the database is the old one plus
the derived constraint. -/
theorem StepSpec.pbc_live {s sub fin : FBoolCheckState} {n : Nat}
    {innerSteps : Array PBCatcher.ProofStep} (c c' : FConstr)
    (hsub : sub = { s with db := s.db.insert s.nextId c', nextId := s.nextId + 1 })
    (hforb : ¬ innerSteps.any innerStepForbidden = true)
    (hall : innerSteps.all (frameStep s.nextId) = true)
    (hfin : execFStepsFuel n sub innerSteps.toList = some fin)
    (hspec : StepSpec sub fin) (s' : FBoolCheckState)
    (h1 : s'.db = (eraseIds fin.db s.nextId (fin.nextId - s.nextId)).insert fin.nextId c)
    (h2 : s'.nextId = fin.nextId + 1) (h3 : s'.occIdx = s.occIdx) (h4 : s'.normIdx = s.normIdx)
    (h5 : s'.idxUpTo = s.idxUpTo) : StepSpec s s' := by
  have hm : s.nextId + 1 ≤ fin.nextId := by have := hspec.1; rw [hsub] at this; exact this
  refine ⟨by omega, fun hi => ?_⟩
  have hisub : IdxInv sub := by
    rw [hsub]; exact IdxInvC.insert hi c' (Nat.le_refl _) (Nat.lt_succ_self _)
  have hifin : IdxInv fin := hspec.2 hisub
  have hfr := (execFStepsFuel_frame n sub innerSteps.toList fin (all_isLStep_of_forbidden hforb)
    hfin).2 s.nextId (by rw [hsub]; exact Nat.le_succ _) (all_toList_of_all hall)
  have hX : ∀ id, (eraseIds fin.db s.nextId (fin.nextId - s.nextId))[id]? = s.db[id]? :=
    eraseIds_restore (fun id hid => by rw [hfr id hid, hsub]; exact insert_getElem?_lt _ hid)
      hi.db_lt hifin.db_lt
  exact IdxInv.of_fields (IdxInvC.insert (IdxInvC.submap hi (SubMap.of_eq hX)) c (by omega)
    (Nat.lt_succ_self _)) s' h1 h2 h3 h4 h5

/-- Insertion of the derived constraint into the database returned by a
`red`/`dom` check. -/
theorem StepSpec.insert_restored {st : FBoolCheckState} {r : Nat × Std.HashMap Nat FConstr}
    (hr : RedSpec st r) (c : FConstr) (s' : FBoolCheckState) (h1 : s'.db = r.2.insert r.1 c)
    (h2 : s'.nextId = r.1 + 1) (h3 : s'.occIdx = st.occIdx) (h4 : s'.normIdx = st.normIdx)
    (h5 : s'.idxUpTo = st.idxUpTo) : StepSpec st s' :=
  ⟨by have := hr.1; omega, fun h => IdxInv.of_fields (IdxInvC.insert
    (IdxInvC.submap h (SubMap.of_eq (hr.2 h.db_lt))) c (Nat.le_of_lt hr.1) (Nat.lt_succ_self _))
    s' h1 h2 h3 h4 h5⟩

theorem StepSpec.of_cond {state st s' : FBoolCheckState} (h1 : st.nextId = state.nextId)
    (h2 : IdxInv state → IdxInv st) (h : StepSpec st s') : StepSpec state s' :=
  ⟨by rw [← h1]; exact h.1, fun hi => h.2 (h2 hi)⟩

theorem redFStep_spec
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (hdb : ExecDbLt execFn)
    (state : FBoolCheckState) (constr : PBCatcher.OPBConstr)
    (substPairs : List (String × String)) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat) (s' : FBoolCheckState)
    (h : redFStep execFn state constr substPairs items qedHint = some s') : StepSpec state s' := by
  unfold redFStep at h
  split at h
  · simp at h
  split at h
  · simp at h
  dsimp only at h
  generalize hst : (if qedHint.isNone = true then state.extendIdx else state) = st at h
  have hst1 : st.nextId = state.nextId := by rw [← hst, condExt_nextId]
  have hst2 : IdxInv state → IdxInv st := fun hi => by rw [← hst]; exact hi.condExt _
  split at h
  · simp at h
  · rename_i fid X hfid
    simp only [Option.some.injEq] at h
    subst h
    have hr := checkFRedAny_spec execFn hm hfr hdb _ _ _ _ _ _ _ _ _ hfid
    apply StepSpec.of_cond hst1 hst2
    exact StepSpec.insert_restored hr _ _ rfl rfl rfl rfl rfl

theorem domFStep_spec
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (hdb : ExecDbLt execFn)
    (state : FBoolCheckState) (constr : PBCatcher.OPBConstr)
    (substPairs : List (String × String)) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat) (s' : FBoolCheckState)
    (h : domFStep execFn state constr substPairs items qedHint = some s') : StepSpec state s' := by
  unfold domFStep at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  · rename_i fid X hfid
    simp only [Option.some.injEq] at h
    subst h
    have hr := checkFDominance_spec execFn hm hfr hdb _ _ _ _ _ _ _ _ hfid
    apply StepSpec.of_cond (extendIdx_nextId state) (fun hi => hi.extendIdx)
    exact StepSpec.insert_restored hr _ _ rfl rfl rfl rfl rfl

theorem delcCheckedFStep_spec
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (hfr : ExecFrame execFn) (hdb : ExecDbLt execFn)
    (state : FBoolCheckState) (ids : List Nat)
    (substPairs : List (String × String))
    (sub : Option (Array PBCatcher.ProofStep × Option Nat)) (s' : FBoolCheckState)
    (h : delcCheckedFStep execFn state ids substPairs sub = some s') : StepSpec state s' := by
  unfold delcCheckedFStep at h
  split at h
  · split at h
    · simp at h
    dsimp only at h
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i _ _ did _ qedHint _ _ _ _ _ _ _ _
    generalize hst : (if qedHint.isNone = true then state.extendIdx else state) = st at h
    have hst1 : st.nextId = state.nextId := by rw [← hst, condExt_nextId]
    have hst2 : IdxInv state → IdxInv st := fun hi => by rw [← hst]; exact hi.condExt _
    split at h
    · -- the subproof on the database itself
      split at h
      · simp at h
      · rename_i fid X hfid
        simp only [Option.some.injEq] at h
        subst h
        have hr := checkFRedAny_spec execFn hm hfr hdb _ _ _ _ _ _ _ _ _ hfid
        have hlt := hr.1
        simp only at hlt
        apply StepSpec.of_cond hst1 hst2
        refine ⟨by simp only; omega, fun hi => ?_⟩
        have hX := hr.2 (fun id c hc => hi.db_lt id c (SubMap.erase _ _ id c hc))
        exact IdxInv.of_fields ((IdxInvC.submap hi ((SubMap.of_eq hX).trans
          (SubMap.erase _ _))).bump (Nat.le_of_lt hlt)) _ rfl rfl rfl rfl rfl
    split at h
    · simp at h
    · rename_i fid X hfid
      simp only [Option.some.injEq] at h
      subst h
      have hlt := (checkFRedAny_spec execFn hm hfr hdb _ _ _ _ _ _ _ _ _ hfid).1
      simp only at hlt
      apply StepSpec.of_cond hst1 hst2
      refine ⟨by simp only; omega, fun hi => ?_⟩
      exact IdxInv.of_fields ((IdxInvC.submap hi (SubMap.erase _ _)).bump
        (Nat.le_of_lt hlt)) _ rfl rfl rfl rfl rfl
  · simp at h

theorem objuFStep_spec
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (hm : ExecMono execFn) (state : FBoolCheckState) (kind : PBCatcher.ObjUpdateKind)
    (pobj : PBCatcher.ProofObjective) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat) (s' : FBoolCheckState)
    (h : objuFStep execFn state kind pobj items qedHint = some s') : StepSpec state s' := by
  unfold objuFStep at h
  split at h
  · simp at h
  split at h
  · simp at h
  dsimp only at h
  revert h
  generalize hp : processFRedItems _ _ _ _ _ = P
  intro h
  rcases P with _ | ⟨fin, proved⟩
  · simp at h
  · have hle := processFRedItems_mono execFn hm _ _ _ _ _ _ hp
    simp only at hle h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨hle, fun hi => IdxInv.of_fields (IdxInvC.bump hi hle) _ rfl rfl rfl rfl rfl⟩
    · simp at h

theorem defOrderFStep_spec
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (state : FBoolCheckState) (od : PBCatcher.OrderDef PBCatcher.ProofStep)
    (s' : FBoolCheckState) (h : defOrderFStep execFn state od = some s') : StepSpec state s' := by
  unfold defOrderFStep at h
  repeat' (first | (split at h) | (dsimp only at h))
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h; exact StepSpec.refl _)

theorem loadOrderFStep_spec (state : FBoolCheckState) (name : String)
    (lits : List PBCatcher.OPBLit) (s' : FBoolCheckState)
    (h : loadOrderFStep state name lits = some s') : StepSpec state s' := by
  unfold loadOrderFStep at h
  repeat' (first | (split at h) | (dsimp only at h))
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h; exact StepSpec.refl _)

/-! ### The fast step loop preserves the invariant -/

theorem StepSpec.same (s s' : FBoolCheckState) (h1 : s'.db = s.db) (h2 : s'.nextId = s.nextId)
    (h3 : s'.occIdx = s.occIdx) (h4 : s'.normIdx = s.normIdx) (h5 : s'.idxUpTo = s.idxUpTo) :
    StepSpec s s' :=
  ⟨by omega, fun h => IdxInv.of_fields h s' h1 h2 h3 h4 h5⟩

theorem StepSpec.restrict (s s' : FBoolCheckState) (h1 : SubMap s'.db s.db)
    (h2 : s'.nextId = s.nextId) (h3 : s'.occIdx = s.occIdx) (h4 : s'.normIdx = s.normIdx)
    (h5 : s'.idxUpTo = s.idxUpTo) : StepSpec s s' :=
  ⟨by omega, fun h => IdxInv.of_fields (IdxInvC.submap h h1) s' rfl h2 h3 h4 h5⟩

theorem StepSpec.insert_next (s : FBoolCheckState) (c : FConstr) (s' : FBoolCheckState)
    (h1 : s'.db = s.db.insert s.nextId c) (h2 : s'.nextId = s.nextId + 1)
    (h3 : s'.occIdx = s.occIdx) (h4 : s'.normIdx = s.normIdx) (h5 : s'.idxUpTo = s.idxUpTo) :
    StepSpec s s' :=
  ⟨by omega, fun h => IdxInv.of_fields (IdxInvC.insert h c (Nat.le_refl _) (Nat.lt_succ_self _))
    s' h1 h2 h3 h4 h5⟩

/-- **Step loop.** Every run of the fast step loop does not lower the id
counter and preserves the index invariant. -/
theorem execFStepsFuel_spec : ∀ (fuel : Nat) (s : FBoolCheckState)
    (steps : List PBCatcher.ProofStep) (s' : FBoolCheckState),
    execFStepsFuel fuel s steps = some s' → StepSpec s s' := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ihf =>
  intro s steps
  induction steps generalizing s with
  | nil =>
    intro s' h
    rw [execFStepsFuel.eq_def] at h
    simp only [Option.some.injEq] at h
    subst h
    exact StepSpec.refl _
  | cons step rest ih =>
    intro s' h
    rw [execFStepsFuel.eq_def] at h
    dsimp only at h
    split at h
    · rename_i s1 hs1
      refine StepSpec.trans ?_ (ih s1 s' h)
      clear h
      cases step
      case pbc constr innerSteps resultId =>
        dsimp only at hs1
        split at hs1
        · simp at hs1
        rename_i hforb
        split at hs1
        · simp at hs1
        rename_i n
        split at hs1
        · split at hs1
          · simp at hs1
          split at hs1
          · -- the subproof on the database itself
            rename_i hall
            split at hs1
            · rename_i finalSub hfin
              split at hs1
              · split at hs1
                · simp at hs1
                · simp only [Option.some.injEq] at hs1
                  subst hs1
                  exact StepSpec.pbc_live _ _ rfl hforb hall hfin
                    (ihf n (Nat.lt_succ_self n) _ _ _ hfin) _ rfl rfl rfl rfl rfl
              · simp at hs1
            · simp at hs1
          · -- the subproof on a copy
            split at hs1
            · rename_i finalSub hfin
              split at hs1
              · split at hs1
                · simp at hs1
                · simp only [Option.some.injEq] at hs1
                  subst hs1
                  exact StepSpec.insert_after (by
                    have := (ihf n (Nat.lt_succ_self n) _ _ _ hfin).1
                    simp only at this
                    omega) _ _ rfl rfl rfl rfl rfl
              · simp at hs1
            · simp at hs1
        · simp at hs1
      all_goals (try dsimp only at hs1)
      all_goals repeat' (first | (split at hs1) | (dsimp only at hs1))
      all_goals first
        | contradiction
        | (simp at hs1; done)
        | (simp only [Option.some.injEq] at hs1; subst hs1; first
            | exact StepSpec.refl _
            | exact StepSpec.same _ _ rfl rfl rfl rfl rfl
            | exact StepSpec.insert_next _ _ _ rfl rfl rfl rfl rfl
            | exact StepSpec.restrict _ _ (SubMap.foldl_erase _ _) rfl rfl rfl rfl)
        | exact redFStep_spec _ (fun _ _ _ h => (ihf _ (by omega) _ _ _ h).1)
            (execFStepsFuel_execFrame _) (execFStepsFuel_execDbLt _) _ _ _ _ _ _ hs1
        | exact domFStep_spec _ (fun _ _ _ h => (ihf _ (by omega) _ _ _ h).1)
            (execFStepsFuel_execFrame _) (execFStepsFuel_execDbLt _) _ _ _ _ _ _ hs1
        | exact delcCheckedFStep_spec _ (fun _ _ _ h => (ihf _ (by omega) _ _ _ h).1)
            (execFStepsFuel_execFrame _) (execFStepsFuel_execDbLt _) _ _ _ _ _ hs1
        | exact objuFStep_spec _ (fun _ _ _ h => (ihf _ (by omega) _ _ _ h).1) _ _ _ _ _ _ hs1
        | exact defOrderFStep_spec _ _ _ _ hs1
        | exact loadOrderFStep_spec _ _ _ _ hs1
        | (simp only [Option.some.injEq] at hs1; subst hs1
           exact StepSpec.insert_after (by
              have := (ihf _ (Nat.lt_succ_self _) _ _ _ ‹execFStepsFuel _ _ _ = some _›).1
              simp only at this
              omega) _ _ rfl rfl rfl rfl rfl)
    · simp at h

theorem execFStepsFuel_mono (fuel : Nat) : ExecMono (execFStepsFuel fuel) :=
  fun s steps s' h => (execFStepsFuel_spec fuel s steps s' h).1

/-- **Every state reached by the fast step loop from a state satisfying the
invariant satisfies it.** -/
theorem execFStepsFuel_idxInv (fuel : Nat) (s : FBoolCheckState)
    (steps : List PBCatcher.ProofStep) (s' : FBoolCheckState) (hs : IdxInv s)
    (h : execFStepsFuel fuel s steps = some s') : IdxInv s' :=
  (execFStepsFuel_spec fuel s steps s' h).2 hs

/-! ### State-level forms for the step-loop simulation -/

theorem IdxInv.insert_at {st : FBoolCheckState} (h : IdxInv st) {fid : Nat} (hf : st.nextId ≤ fid)
    (c : FConstr) : IdxInv { st with db := st.db.insert fid c, nextId := fid + 1 } :=
  IdxInvC.insert h c hf (Nat.lt_succ_self _)

theorem IdxInv.insert_next {st : FBoolCheckState} (h : IdxInv st) (c : FConstr) :
    IdxInv { st with db := st.db.insert st.nextId c, nextId := st.nextId + 1 } :=
  h.insert_at (Nat.le_refl _) c

theorem IdxInv.bump {st : FBoolCheckState} (h : IdxInv st) {n : Nat} (hn : st.nextId ≤ n) :
    IdxInv { st with nextId := n } :=
  IdxInvC.bump h hn

theorem IdxInv.insertAll {st : FBoolCheckState} (h : IdxInv st) (cs : List Constr) :
    IdxInv { st with db := insertAllF st.db st.nextId cs, nextId := st.nextId + cs.length } :=
  IdxInvC.insertAll cs st.db st.nextId st.nextId h (Nat.le_refl _)

theorem IdxInv.restrict {st : FBoolCheckState} (h : IdxInv st) {db : Std.HashMap Nat FConstr}
    (hs : SubMap db st.db) : IdxInv { st with db := db } :=
  IdxInvC.submap h hs

theorem DBRel_filter_id {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (h : DBRel fdb db) (g : Nat → Bool) :
    DBRel (fdb.filter fun i _ => g i) (db.filter fun i _ => g i) := by
  intro id
  rw [getElem?_filter_id, getElem?_filter_id]
  split
  · exact h id
  · rfl

theorem DBInv_submap {m1 m2 : Std.HashMap Nat FConstr} (h : DBInv m2) (hs : SubMap m1 m2) :
    DBInv m1 := fun id c hc => h id c (hs id c hc)

/-- **`red` (`redFStep`/`checkFRedAny`), database goals.** For a state whose
indices cover its database (after `extendIdx`, `extendIdx_covers`), the fast
database-goal check equals the verified one of `redStep`, whose goal database
is the core under `strengthening_to_core` and the whole database otherwise. -/
theorem dbGoalsCoveredF_red (st : FBoolCheckState) (hc : IdxCovers st.occIdx st.normIdx st.db)
    (dbV : Std.HashMap Nat Constr) (hrel : DBRel st.db dbV) (hinv : DBInv st.db)
    (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr) (proved : List (String × Constr)) :
    dbGoalsCoveredF subst nC st.db st.db
        (if st.s2c then fun id => st.coreIds.contains id else fun _ => true)
        st.occIdx st.normIdx proved =
      (if st.s2c then dbV.filter (fun id _ => st.coreIds.contains id) else dbV).toList.all
        (fun p => dbGoalCovered subst nC dbV proved p.2) := by
  cases st.s2c
  · exact dbGoalsCoveredF_eq_all subst nC st.db st.db dbV dbV st.occIdx st.normIdx proved
      hrel hinv.wf hc.occ_cov hrel hinv hc.key_cov hc.key_auth
  · exact dbGoalsCoveredF_eq_filter subst nC st.db st.db dbV dbV _ st.occIdx st.normIdx proved
      hrel hinv.wf hc.occ_cov hrel hinv hc.key_cov hc.key_auth

/-- **Checked `delc` (`delcCheckedFStep`), database goals.** The goal and
lookup database is the remaining core; the indices are those of the state
before the deletion. -/
theorem dbGoalsCoveredF_delc (st : FBoolCheckState)
    (hc : IdxCovers st.occIdx st.normIdx st.db)
    (dbV : Std.HashMap Nat Constr) (hrel : DBRel st.db dbV) (hinv : DBInv st.db) (did : Nat)
    (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr) (proved : List (String × Constr)) :
    dbGoalsCoveredF subst nC
        ((st.db.erase did).filter fun id _ => (st.coreIds.erase did).contains id)
        ((st.db.erase did).filter fun id _ => (st.coreIds.erase did).contains id)
        (fun _ => true) st.occIdx st.normIdx proved =
      ((dbV.erase did).filter fun id _ => (st.coreIds.erase did).contains id).toList.all
        (fun p => dbGoalCovered subst nC
          ((dbV.erase did).filter fun id _ => (st.coreIds.erase did).contains id) proved p.2) := by
  have hs : SubMap ((st.db.erase did).filter fun id _ => (st.coreIds.erase did).contains id)
      st.db := (SubMap.filter _ _).trans (SubMap.erase _ _)
  have hc' := hc.mono hs
  have hrel' := DBRel_filter_id (DBRel_erase hrel did) (fun id => (st.coreIds.erase did).contains id)
  have hinv' := DBInv_submap hinv hs
  exact dbGoalsCoveredF_eq_all subst nC _ _ _ _ st.occIdx st.normIdx proved hrel' hinv'.wf
    hc'.occ_cov hrel' hinv' hc'.key_cov hc'.key_auth

/-- **`dom` (`checkFDominance`), core goals.** -/
theorem dbGoalsCoveredDomF_dom (st : FBoolCheckState)
    (hc : IdxCovers st.occIdx st.normIdx st.db)
    (dbV : Std.HashMap Nat Constr) (hrel : DBRel st.db dbV) (hinv : DBInv st.db)
    (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (proved : List (String × Constr × Option PBCatcher.ScopeKind)) :
    dbGoalsCoveredDomF subst nC st.db st.db (fun id => st.coreIds.contains id)
        st.occIdx st.normIdx proved =
      (dbV.filter fun id _ => st.coreIds.contains id).toList.all
        (fun p => dbGoalCoveredDom subst nC (dbV.filter fun id _ => st.coreIds.contains id) dbV
          proved p.2) :=
  dbGoalsCoveredDomF_eq subst nC st.db st.db dbV dbV _ st.occIdx st.normIdx proved
    hrel hinv.wf hc.occ_cov hrel hinv hc.key_cov hc.key_auth

/-- **Aux freshness (`domFStep`, `checkFRedOrder`)** on any sub-database of a
covered database (the whole database for `dom` and `red`, the database
without the deleted id for checked `delc`). -/
theorem domFreshF_state (st : FBoolCheckState) (hc : IdxCovers st.occIdx st.normIdx st.db)
    (fdb : Std.HashMap Nat FConstr) (hs : SubMap fdb st.db) (dbV : Std.HashMap Nat Constr)
    (hrel : DBRel fdb dbV) (hwf : DBWF fdb) (A : List Nat) (nc : Constr) (obj : Objective)
    (subst : List (Nat × Sat.PB.SubstVal)) :
    domFreshF A st.occIdx fdb nc obj subst = domFresh A dbV nc obj subst :=
  domFreshF_eq A st.occIdx fdb dbV nc obj subst hrel hwf (hc.mono hs).occ_cov (hc.mono hs).occ_auth

end PBCatcher.Reflect.Fast.IndexRefine
