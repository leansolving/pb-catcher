/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.FConstrRefine
import PBCatcher.IndexRefine

/-!
# The fast step loop equals the verified one

The verified checker `PBCatcher.Reflect.checkProofBool` and
`PBCatcher.Reflect.proofClaim?` (step loop `execStepsFuel`, `Reflect.lean`)
has a soundness proof; the theorem-producing commands (`ReflectCmd.lean` and
the application modules) natively evaluate the array-based fast checker of
`ReflectFast.lean` (step loop `execFStepsFuel`) under its own name. This file
proves, for all inputs,

* `checkProofBoolFast_eq : Fast.checkProofBoolFast constrs numVars objective names proofStr =
  checkProofBool constrs numVars objective names proofStr`,
* `proofClaimFast?_eq : Fast.proofClaimFast? constrs numVars objective offset names proofStr =
  proofClaim? constrs numVars objective offset names proofStr`,
* `checkProofClaimBoolFast_eq` (the Boolean claim entry points, from
  `proofClaimFast?_eq`),

from the loop simulation `execStepsFuel_rel` (from states related by
`StateRel`, both loops fail or both succeed with related states), the
per-step simulation `stepF_rel` (every constructor of `ProofStep`), and the
simulations of the subproof drivers and checks (`processRedItems_rel`,
`processGoalItems_rel`, `processScopedItems_rel`, `checkRedundance_rel`,
`checkRedOrder_rel`, `checkRedAny_rel`, `redStep_rel`, `delcCheckedStep_rel`,
`checkDominance_rel`, `domStep_rel`, `objuStep_rel`, `loadOrderStep_rel`,
`checkSpecChain_rel`, `checkOrderProof_rel`, `defOrderStep_rel`). The
constraint-level and index-level equations come from `ReflectFastRefine.lean`,
`NormalizeFRefine.lean`, `FConstrRefine.lean` and `IndexRefine.lean`.

**What this establishes.** The fast checker is equal, as a Lean function, to
the verified definition. Every produced theorem uses this inside its proof
term: the native axiom states `Fast.checkProofBoolFast … = true` (or
`Fast.checkProofClaimBoolFast … = true`), `checkProofBoolFast_eq` (or
`checkProofClaimBoolFast_eq`) rewrites it to the statement about the verified
checker, and `checkProof_sound` (or `checkProofClaim_sound`) concludes; the
kernel checks each step. The one project-level `@[implemented_by]` that the
compiled fast code reaches, `normalizeConstr` → `normalizeConstrFast`, is
covered by `NormRefine.normalizeConstrFast_eq`, which is not part of the
produced proof terms.

**What it does not establish.** The Lean compiler, the runtime (including
the C implementations of `Array`, `ByteArray`, `String` and `Nat`
primitives), the `implemented_by`/`extern` code of the core library and the
native evaluation mechanism (`Lean.Meta.nativeEqTrue`, which adds one
axiom per use) stay trusted: the theorems are about the Lean definitions,
not about the machine code produced from them. The proof parser
(`parseVeriPBProofWith`) and `pbcDepth` (a `partial` function, logically
opaque) appear identically on both sides and are not unfolded; nothing is
proved about them here.

The step bodies are compared through verbatim copies `stepF`/`stepV` of the
step `match` of the two loops; `execFStepsFuel_cons`/`execStepsFuel_cons`
prove by `rfl` that the loops run exactly these bodies.
-/

namespace PBCatcher.Reflect.Fast.StepRefine


open PBCatcher PBCatcher.Reflect

/-! ### Copies of the step bodies

`stepF` and `stepV` are the bodies of the step `match` of `execFStepsFuel`
and `execStepsFuel`, copied verbatim; `execFStepsFuel_cons` and
`execStepsFuel_cons` prove by `rfl` that the loops run them, so the copies
add nothing to the trusted base. -/

/-- One step of the fast loop (verbatim copy of the step `match` of
`execFStepsFuel`). -/
def stepF (fuel : Nat) (state : FBoolCheckState) (step : PBCatcher.ProofStep) :
    Option FBoolCheckState :=
    match step with
      | .formulaSize n =>
        if state.formulaSize != n then none else some state
      | .pol ops =>
        match execFPolRPNBool ops state.db with
        | some result =>
          let newDb := state.db.insert state.nextId
            (normalizeFConstr result)
          some { state with db := newDb, nextId := state.nextId + 1 }
        | none => none
      | .rup constr hints =>
        match PBCatcher.opbConstrToPB constr with
        | .ok pbConstr =>
          let fc := toFConstr pbConstr
          if !verifyFRupBool (rupNegateF fc) hints state.db
              state.numVars then none
          else
            let newDb := state.db.insert state.nextId
              (normalizeFConstr fc)
            some { state with db := newDb, nextId := state.nextId + 1 }
        | .error _ => none
      | .pbc constr innerSteps resultId =>
        if innerSteps.any innerStepForbidden then none
        else match fuel with
        | 0 => none
        | n + 1 =>
          match PBCatcher.opbConstrToPB constr with
          | .ok pbConstr =>
            let fc := toFConstr pbConstr
            let cs := fc.coeffSum
            if fc.degree > cs then none
            else
              let savedDb := state.db
              let negId := state.nextId
              let dbWithNeg := state.db.insert negId
                (normalizeFConstr (fc.negateWith cs))
              let subState : FBoolCheckState :=
                { state with db := dbWithNeg, nextId := negId + 1 }
              match execFStepsFuel n subState innerSteps.toList with
              | some finalSub =>
                match finalSub.db[resultId]? with
                | some c =>
                  if !c.isContra then none
                  else
                    let restoredDb := savedDb.insert finalSub.nextId
                      (normalizeFConstr fc)
                    some { state with
                      db := restoredDb
                      nextId := finalSub.nextId + 1 }
                | none => none
              | none => none
          | .error _ => none
      | .ia constr premise =>
        match premise with
        | none => none
        | some pid =>
          match state.db[pid]? with
          | none => none
          | some S =>
            match PBCatcher.opbConstrToPB constr with
            | .error _ => none
            | .ok T0 =>
              let T := normalizeFConstr (toFConstr T0)
              if impliesSyntacticF (normalizeFConstr S) T then
                some { state with
                  db := state.db.insert state.nextId T
                  nextId := state.nextId + 1 }
              else none
      | .red constr substPairs goals =>
        match fuel with
        | 0 => none
        | n + 1 =>
          redFStep (execFStepsFuel n) state constr substPairs (goalsToItems goals) none
      | .dom constr substPairs goals =>
        match fuel with
        | 0 => none
        | n + 1 =>
          domFStep (execFStepsFuel n) state constr substPairs (goalsToItems goals) none
      | .strengthening rule constr substPairs items qedHint =>
        match rule with
        | .dom =>
          match fuel with
          | 0 => none
          | n + 1 =>
            domFStep (execFStepsFuel n) state constr substPairs items.toList qedHint
        | .red =>
          match fuel with
          | 0 => none
          | n + 1 =>
            redFStep (execFStepsFuel n) state constr substPairs items.toList qedHint
      | .delcChecked ids substPairs sub =>
        match fuel with
        | 0 => none
        | n + 1 => delcCheckedFStep (execFStepsFuel n) state ids substPairs sub
      | .deld ids =>
        if ids.any state.coreIds.contains ||
            (state.coreOnly && ids.any state.db.contains) then none
        else some { state with
          db := ids.foldl (fun db id => db.erase id) state.db
          coreIds := ids.foldl (fun s id => s.erase id) state.coreIds }
      | .delc ids =>
        if (state.ord.isSome || state.s2c) && !allCoreF state then none
        else some { state with
          db := ids.foldl (fun db id => db.erase id) state.db
          coreIds := ids.foldl (fun s id => s.erase id) state.coreIds
          chk := false }
      | .core ids =>
        if ids.all state.db.contains then
          some { state with coreIds := ids.foldl (fun s id => s.insert id) state.coreIds }
        else none
      | .coreRange lo hi =>
        let core' := state.db.keys.foldl
          (fun s id => if lo ≤ id ∧ id < hi then s.insert id else s) state.coreIds
        some { state with coreIds := core' }
      | .strengtheningToCore on =>
        if on then some { state with coreIds := allIdsF state.db, s2c := true }
        else some { state with s2c := false }
      | .loadOrder (some name) lits => loadOrderFStep state name lits
      | .loadOrder none _ =>
        if state.ord.isSome then some { state with ord := none } else none
      | .defOrder od =>
        match fuel with
        | 0 => none
        | n + 1 => defOrderFStep (execFStepsFuel n) state od
      | .conclusionNone => some state
      | .output => some state
      | .conclusion id =>
        match state.db[id]? with
        | some c => if c.isContra then some state else none
        | none => none
      | .sol lits value =>
        match checkSolutionValsF state.origConstrs state.objective
            state.curObj lits with
        | none => none
        | some (bo, bc) =>
          if !solValueOk state.curOffset bc value then none
          else some { state with
            best := updBest state.best ((bc : Int) + state.curOffset)
            bestWit := updBestWit state.chk state.bestWit
              ((bo : Int) + state.offset) }
      | .soli lits value =>
        match checkSolutionValsF state.origConstrs state.objective
            state.curObj lits with
        | none => none
        | some (bo, bc) =>
          if !solValueOk state.curOffset bc value then none
          else some { state with
            db := state.db.insert state.nextId
              (toFConstr (improveConstr state.curObj bc))
            nextId := state.nextId + 1
            best := updBest state.best ((bc : Int) + state.curOffset)
            bestWit := updBestWit state.chk state.bestWit
              ((bo : Int) + state.offset)
            coreIds := state.coreIds.insert state.nextId }
      | .obji v =>
        if !state.hasObj then none
        else some { state with
          db := state.db.insert state.nextId
            (toFConstr (objiConstr state.curObj state.curOffset v))
          nextId := state.nextId + 1
          best := updBest state.best v
          coreIds := state.coreIds.insert state.nextId }
      | .eobj pobj =>
        if eobjOk state.hasObj state.curObj state.curOffset pobj then some state
        else none
      | .obju kind pobj (some (items, qedHint)) =>
        match fuel with
        | 0 => none
        | n + 1 => objuFStep (execFStepsFuel n) state kind pobj items.toList qedHint
      | .obju _ _ none => none
      | .outputClaim _ _ => some state
      | .conclusionSat _ => some state
      | .conclusionBounds _ _ _ _ => some state
      | _ => none  -- statements the checker does not support yet

/-- One step of the verified loop (verbatim copy of the step `match` of
`execStepsFuel`). -/
def stepV (fuel : Nat) (state : BoolCheckState) (step : PBCatcher.ProofStep) :
    Option BoolCheckState :=
    match step with
      | .formulaSize n =>
        if state.formulaSize != n then none else some state
      | .pol ops =>
        match execPolRPNBool ops state.db with
        | some result =>
          let newDb := state.db.insert state.nextId
            (PBCatcher.normalizeConstr result)
          some { state with db := newDb, nextId := state.nextId + 1 }
        | none => none
      | .rup constr hints =>
        match PBCatcher.opbConstrToPB constr with
        | .ok pbConstr =>
          if !verifyRupBool (rupNegate pbConstr) hints state.db
              state.numVars then none
          else
            let newDb := state.db.insert state.nextId
              (PBCatcher.normalizeConstr pbConstr)
            some { state with db := newDb, nextId := state.nextId + 1 }
        | .error _ => none
      | .ia constr premise =>
        match premise with
        | none => none
        | some pid =>
          match state.db[pid]? with
          | none => none
          | some S =>
            match PBCatcher.opbConstrToPB constr with
            | .error _ => none
            | .ok T0 =>
              if impliesSyntactic (PBCatcher.normalizeConstr S)
                  (PBCatcher.normalizeConstr T0) then
                some { state with
                  db := state.db.insert state.nextId (PBCatcher.normalizeConstr T0)
                  nextId := state.nextId + 1 }
              else none
      | .pbc constr innerSteps resultId =>
        if innerSteps.any innerStepForbidden then none
        else match fuel with
        | 0 => none
        | n + 1 =>
          match PBCatcher.opbConstrToPB constr with
          | .ok pbConstr =>
            if pbConstr.degree > pbConstr.coeffSum then none
            else
              let savedDb := state.db
              let negId := state.nextId
              let dbWithNeg := state.db.insert negId
                (PBCatcher.normalizeConstr pbConstr.negate)
              let subState : BoolCheckState :=
                { state with db := dbWithNeg, nextId := negId + 1 }
              match execStepsFuel n subState innerSteps.toList with
              | some finalSub =>
                match finalSub.db[resultId]? with
                | some c =>
                  if !c.isContra then none
                  else
                    let restoredDb := savedDb.insert finalSub.nextId
                      (PBCatcher.normalizeConstr pbConstr)
                    some { state with
                      db := restoredDb
                      nextId := finalSub.nextId + 1 }
                | none => none
              | none => none
          | .error _ => none
      -- `red` and checked `delc` get the order goals while an order is
      -- loaded (`checkRedAny`); `obju` runs unchanged, its two objective
      -- goals give the equality the invariant needs
      | .red constr substPairs goals =>
        match fuel with
        | 0 => none
        | n + 1 =>
          redStep (execStepsFuel n) state constr substPairs (goalsToItems goals) none
      -- dominance: needs a loaded order (`domStep`)
      | .dom constr substPairs goals =>
        match fuel with
        | 0 => none
        | n + 1 =>
          domStep (execStepsFuel n) state constr substPairs (goalsToItems goals) none
      | .strengthening rule constr substPairs items qedHint =>
        match rule with
        | .dom =>
          match fuel with
          | 0 => none
          | n + 1 =>
            domStep (execStepsFuel n) state constr substPairs items.toList qedHint
        | .red =>
          match fuel with
          | 0 => none
          | n + 1 =>
            redStep (execStepsFuel n) state constr substPairs items.toList qedHint
      | .delcChecked ids substPairs sub =>
        match fuel with
        | 0 => none
        | n + 1 => delcCheckedStep (execStepsFuel n) state ids substPairs sub
      | .deld ids =>
        -- `deld` deletes derived constraints only (VeriPB, CakePB); inside
        -- a core-only subproof every constraint is core
        if ids.any state.coreIds.contains ||
            (state.coreOnly && ids.any state.db.contains) then none
        else some { state with
          db := ids.foldl (fun db id => db.erase id) state.db
          coreIds := ids.foldl (fun s id => s.erase id) state.coreIds }
      | .delc ids =>
        -- unchecked deletion; while an order is loaded or under
        -- `strengthening_to_core` CakePB requires every constraint to be core;
        -- checked deletion is off from here on
        if (state.ord.isSome || state.s2c) && !allCore state then none
        else some { state with
          db := ids.foldl (fun db id => db.erase id) state.db
          coreIds := ids.foldl (fun s id => s.erase id) state.coreIds
          chk := false }
      | .core ids =>
        if ids.all state.db.contains then
          some { state with coreIds := ids.foldl (fun s id => s.insert id) state.coreIds }
        else none
      | .coreRange lo hi =>
        let core' := state.db.keys.foldl
          (fun s id => if lo ≤ id ∧ id < hi then s.insert id else s) state.coreIds
        some { state with coreIds := core' }
      | .strengtheningToCore on =>
        if on then some { state with coreIds := allIds state.db, s2c := true }
        else some { state with s2c := false }
      | .loadOrder (some name) lits => loadOrderStep state name lits
      -- unloading needs a loaded order (CakePB `UnloadOrder`)
      | .loadOrder none _ =>
        if state.ord.isSome then some { state with ord := none } else none
      | .defOrder od =>
        match fuel with
        | 0 => none
        | n + 1 => defOrderStep (execStepsFuel n) state od
      | .output => some state
      | .conclusionNone => some state
      | .conclusion id =>
        match state.db[id]? with
        | some c => if c.isContra then some state else none
        | none => none
      -- solution logging: the solution satisfies the original formula; its
      -- value under the current objective is checked against `: v`, lowers
      -- the threshold `best` and (`soli`) gives the improvement constraint;
      -- its value under the original objective lowers `bestWit` while
      -- checked deletion is on (CakePB `bound`, VeriPB
      -- `best_valid_objective_value`)
      | .sol lits value =>
        match checkSolutionVals state.origConstrs state.objective
            state.curObj lits with
        | none => none
        | some (bo, bc) =>
          if !solValueOk state.curOffset bc value then none
          else some { state with
            best := updBest state.best ((bc : Int) + state.curOffset)
            bestWit := updBestWit state.chk state.bestWit
              ((bo : Int) + state.offset) }
      | .soli lits value =>
        match checkSolutionVals state.origConstrs state.objective
            state.curObj lits with
        | none => none
        | some (bo, bc) =>
          if !solValueOk state.curOffset bc value then none
          else some { state with
            db := state.db.insert state.nextId (improveConstr state.curObj bc)
            nextId := state.nextId + 1
            best := updBest state.best ((bc : Int) + state.curOffset)
            bestWit := updBestWit state.chk state.bestWit
              ((bo : Int) + state.offset)
            coreIds := state.coreIds.insert state.nextId }
      -- `obji v`: no solution; the improvement constraint for the value `v`
      -- (core) and the threshold are updated, `bestWit` is not
      | .obji v =>
        if !state.hasObj then none
        else some { state with
          db := state.db.insert state.nextId
            (objiConstr state.curObj state.curOffset v)
          nextId := state.nextId + 1
          best := updBest state.best v
          coreIds := state.coreIds.insert state.nextId }
      -- objective statements: `eobj` checks, `obju` changes the
      -- current objective after a core-only subproof
      | .eobj pobj =>
        if eobjOk state.hasObj state.curObj state.curOffset pobj then some state
        else none
      | .obju kind pobj (some (items, qedHint)) =>
        match fuel with
        | 0 => none
        | n + 1 => objuStep (execStepsFuel n) state kind pobj items.toList qedHint
      | .obju _ _ none => none  -- CakePB: the subproof is required
      -- output claims: checked as the footer (`outputClaimOk`)
      | .outputClaim _ _ => some state
      | .conclusionSat _ => some state
      | .conclusionBounds _ _ _ _ => some state
      | _ => none  -- statements the checker does not support yet

theorem execFStepsFuel_cons (fuel : Nat) (s : FBoolCheckState) (step : PBCatcher.ProofStep)
    (rest : List PBCatcher.ProofStep) :
    execFStepsFuel fuel s (step :: rest) =
      match stepF fuel s step with
      | some s' => execFStepsFuel fuel s' rest
      | none => none := by
  rw [execFStepsFuel.eq_def]
  rfl

theorem execStepsFuel_cons (fuel : Nat) (s : BoolCheckState) (step : PBCatcher.ProofStep)
    (rest : List PBCatcher.ProofStep) :
    execStepsFuel fuel s (step :: rest) =
      match stepV fuel s step with
      | some s' => execStepsFuel fuel s' rest
      | none => none := by
  rw [execStepsFuel.eq_def]
  rfl


/-! ### The relations -/

/-- Two options related by `R`: both `none`, or both `some` with related
values. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-! ### Helpers: databases and core sets -/

theorem DBRel_insert' {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (h : DBRel fdb db) (k : Nat) {fc : FConstr} {c : Constr} (hc : fromFConstr fc = c) :
    DBRel (fdb.insert k fc) (db.insert k c) := by
  rw [← hc]; exact DBRel_insert h k fc

/-- Two core sets with the same members. -/
def CoreEq (A B : Std.HashSet Nat) : Prop := ∀ id, A.contains id = B.contains id

theorem CoreEq.insert {A B : Std.HashSet Nat} (h : CoreEq A B) (k : Nat) :
    CoreEq (A.insert k) (B.insert k) := by
  intro id; rw [Std.HashSet.contains_insert, Std.HashSet.contains_insert, h id]

theorem CoreEq.erase {A B : Std.HashSet Nat} (h : CoreEq A B) (k : Nat) :
    CoreEq (A.erase k) (B.erase k) := by
  intro id; rw [Std.HashSet.contains_erase, Std.HashSet.contains_erase, h id]

theorem CoreEq.foldl_erase : ∀ (ids : List Nat) {A B : Std.HashSet Nat}, CoreEq A B →
    CoreEq (ids.foldl (fun s id => s.erase id) A) (ids.foldl (fun s id => s.erase id) B)
  | [], _, _, h => h
  | i :: is, _, _, h => CoreEq.foldl_erase is (h.erase i)

theorem CoreEq.foldl_insert : ∀ (ids : List Nat) {A B : Std.HashSet Nat}, CoreEq A B →
    CoreEq (ids.foldl (fun s id => s.insert id) A) (ids.foldl (fun s id => s.insert id) B)
  | [], _, _, h => h
  | i :: is, _, _, h => CoreEq.foldl_insert is (h.insert i)

theorem foldl_if_insert_contains (P : Nat → Prop) [DecidablePred P] :
    ∀ (L : List Nat) (S : Std.HashSet Nat) (x : Nat),
      (L.foldl (fun s id => if P id then s.insert id else s) S).contains x =
        (S.contains x || (decide (x ∈ L) && decide (P x)))
  | [], S, x => by simp
  | i :: L, S, x => by
    rw [List.foldl_cons, foldl_if_insert_contains P L _ x]
    by_cases hp : P i
    · rw [if_pos hp, Std.HashSet.contains_insert]
      by_cases hx : i = x
      · subst hx; simp [hp]
      · have hx' : ¬ x = i := Ne.symm hx
        simp [beq_eq_false_iff_ne.mpr hx, hx']
    · rw [if_neg hp]
      by_cases hx : i = x
      · subst hx; simp [hp]
      · have hx' : ¬ x = i := Ne.symm hx
        simp [hx']

theorem CoreEq.foldl_if_keys {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) (P : Nat → Prop) [DecidablePred P] {A B : Std.HashSet Nat}
    (h : CoreEq A B) :
    CoreEq (fdb.keys.foldl (fun s id => if P id then s.insert id else s) A)
      (db.keys.foldl (fun s id => if P id then s.insert id else s) B) := by
  intro x
  rw [foldl_if_insert_contains, foldl_if_insert_contains, h x]
  simp only [decide_eq_decide.mpr (DBRel_mem_keys hrel x)]

theorem CoreEq.allIds {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) : CoreEq (allIdsF fdb) (allIds db) :=
  allIdsF_contains hrel

theorem CoreEq.contains_fun {A B : Std.HashSet Nat} (h : CoreEq A B) :
    (fun id => A.contains id) = (fun id => B.contains id) := funext h

theorem DBRel_contains_fun {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) : (fun id => fdb.contains id) = (fun id => db.contains id) :=
  funext (DBRel_contains hrel)

/-- The state relation of the simulation. Field by field:
* `db`: the fast database decodes id by id to the verified one (`DBRel`), and
  every fast constraint is well-formed with a truthful block flag (`DBInv`);
* `occIdx`, `normIdx`, `idxUpTo`, `idxCount` (fast only): the index
  invariant `IdxInv` of `IndexRefine.lean`;
* `coreIds`: the same members (the sets are built in different orders, by
  folds over the keys of different hash maps, so only membership is
  compared);
* every other field (`origConstrs`, `objective`, `offset`, `curObj`,
  `curOffset`, `best`, `bestWit`, `chk`, `hasObj`, `coreOnly`, `nextId`,
  `numVars`, `formulaSize`, `s2c`, `orders`, `ord`): equal. -/
structure StateRel (fs : FBoolCheckState) (s : BoolCheckState) : Prop where
  db : DBRel fs.db s.db
  inv : DBInv fs.db
  idx : IndexRefine.IdxInv fs
  core : CoreEq fs.coreIds s.coreIds
  origConstrs : fs.origConstrs = s.origConstrs
  objective : fs.objective = s.objective
  offset : fs.offset = s.offset
  curObj : fs.curObj = s.curObj
  curOffset : fs.curOffset = s.curOffset
  best : fs.best = s.best
  bestWit : fs.bestWit = s.bestWit
  chk : fs.chk = s.chk
  hasObj : fs.hasObj = s.hasObj
  coreOnly : fs.coreOnly = s.coreOnly
  nextId : fs.nextId = s.nextId
  numVars : fs.numVars = s.numVars
  formulaSize : fs.formulaSize = s.formulaSize
  s2c : fs.s2c = s.s2c
  orders : fs.orders = s.orders
  ord : fs.ord = s.ord

/-- Simulation hypothesis on a pair of step executors. -/
def ExecSim (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState) : Prop :=
  ∀ fs s steps, StateRel fs s → OptRel StateRel (execF fs steps) (execV s steps)

theorem OptRel.bind {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop}
    (a : Option α) (b : Option β) (f : α → Option γ) (g : β → Option δ)
    (hfg : ∀ x y, R x y → OptRel R' (f x) (g y)) :
    OptRel R a b → OptRel R' (match a with | some x => f x | none => none)
      (match b with | some y => g y | none => none) := by
  intro h
  cases a <;> cases b <;> simp only [OptRel] at h ⊢
  · exact hfg _ _ h

theorem OptRel.none_none {α β : Type} {R : α → β → Prop} : OptRel R (none : Option α) none :=
  trivial

theorem OptRel.some_some {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    OptRel R (some a) (some b) := h

/-! ### State-relation updates -/

theorem DBRel_insert2 {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (h : DBRel fdb db) {k k' : Nat} (hk : k = k') {fc : FConstr} {c : Constr}
    (hc : fromFConstr fc = c) : DBRel (fdb.insert k fc) (db.insert k' c) := by
  subst hk; exact DBRel_insert' h k hc

theorem CoreEq.contains_eq {A B : Std.HashSet Nat} (h : CoreEq A B) : A.contains = B.contains :=
  funext h

theorem DBRel_contains_eq {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) : fdb.contains = db.contains :=
  funext (DBRel_contains hrel)

theorem allCoreF_eq {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s) :
    allCoreF fs = allCore s := by
  unfold allCoreF allCore
  rw [DBRel_keys_all h.db, h.core.contains_eq]

theorem StateRel.insert_next {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (fc : FConstr) (c : Constr) (hc : fromFConstr fc = c) (hinv : FInv fc) :
    StateRel { fs with db := fs.db.insert fs.nextId fc, nextId := fs.nextId + 1 }
      { s with db := s.db.insert s.nextId c, nextId := s.nextId + 1 } :=
  { h with
    db := DBRel_insert2 h.db h.nextId hc
    inv := DBInv_insert h.inv _ _ hinv
    idx := IndexRefine.IdxInv.insert_next h.idx fc
    nextId := by simp only [h.nextId] }

theorem OptRel.cases {α β : Type} {R : α → β → Prop} {a : Option α} {b : Option β}
    (h : OptRel R a b) : (a = none ∧ b = none) ∨ ∃ x y, a = some x ∧ b = some y ∧ R x y := by
  cases a <;> cases b <;> simp only [OptRel] at h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨_, _, rfl, rfl, h⟩

theorem DBRel.cases {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (h : DBRel fdb db) (id : Nat) :
    (fdb[id]? = none ∧ db[id]? = none) ∨
      ∃ c, fdb[id]? = some c ∧ db[id]? = some (fromFConstr c) := by
  have := h id
  cases hf : fdb[id]? <;> cases hv : db[id]? <;> rw [hf, hv] at this <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨_, rfl, by rw [this]⟩

theorem OptRel.of_eq_some {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s) :
    OptRel StateRel (some fs) (some s) := h

/-! ### Subproof drivers -/

/-- Result relation of the subproof drivers: related states, equal side data. -/
def PRel {γ : Type} (a : FBoolCheckState × γ) (b : BoolCheckState × γ) : Prop :=
  StateRel a.1 b.1 ∧ a.2 = b.2

theorem StateRel.insertAll {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (cs : List Constr) :
    StateRel { fs with db := insertAllF fs.db fs.nextId cs, nextId := fs.nextId + cs.length }
      { s with db := insertAll s.db s.nextId cs, nextId := s.nextId + cs.length } :=
  { h with
    db := by rw [← h.nextId]; exact (insertAllF_rel cs fs.db s.db fs.nextId h.db h.inv).1
    inv := (insertAllF_rel cs fs.db s.db fs.nextId h.db h.inv).2
    idx := IndexRefine.IdxInv.insertAll h.idx cs
    nextId := by simp only [h.nextId] }

theorem StateRel.bump {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    {n m : Nat} (hn : fs.nextId ≤ n) (hnm : n = m) :
    StateRel { fs with nextId := n } { s with nextId := m } :=
  { h with idx := IndexRefine.IdxInv.bump h.idx hn, nextId := hnm }

theorem StateRel.negGoal {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (G : Constr) :
    StateRel { fs with db := fs.db.insert fs.nextId (toFConstr (negTriv G)), nextId := fs.nextId + 1 }
      { s with db := s.db.insert s.nextId (negTriv G), nextId := s.nextId + 1 } :=
  h.insert_next _ _ (fromFConstr_toFConstr _) (toFConstr_inv _)

/-- The verified `processRedItems` on an item that is not a closed `proofgoal`. -/
theorem processRedItems_cons_other
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (goalOf : String → Option Constr) (s : BoolCheckState) (item : PBCatcher.ProofStep)
    (rest : List PBCatcher.ProofStep) (proved : List (String × Constr))
    (hnot : ∀ gid steps hh, item = .proofgoal gid steps (some hh) → False) :
    processRedItems execV goalOf s (item :: rest) proved =
      if isLStep item then
        match execV s [item] with
        | some st' => processRedItems execV goalOf st' rest proved
        | none => none
      else none := by
  cases item
  all_goals first
    | (exfalso; exact hnot _ _ _ rfl)
    | rfl
    | skip
  rename_i gid steps hh
  cases hh with
  | none => rfl
  | some hh => exact (hnot _ _ _ rfl).elim

theorem processGoalItems_cons_other
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (cur : Option PBCatcher.ScopeKind) (s : BoolCheckState)
    (item : PBCatcher.ProofStep) (rest : List PBCatcher.ProofStep) proved contras
    (hnot : ∀ gid steps hh, item = .proofgoal gid steps (some hh) → False) :
    processGoalItems execV goalOf strictId strictPrem cur s (item :: rest) proved contras =
      if isLStep item then
        match execV s [item] with
        | some st' => processGoalItems execV goalOf strictId strictPrem cur st' rest proved contras
        | none => none
      else none := by
  cases item
  all_goals first
    | (exfalso; exact hnot _ _ _ rfl)
    | rfl
    | skip
  rename_i gid steps hh
  cases hh with
  | none => rfl
  | some hh => exact (hnot _ _ _ rfl).elim

theorem processScopedItems_cons_other
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (scopePrem : PBCatcher.ScopeKind → Option (List Constr))
    (s : BoolCheckState) (item : PBCatcher.ProofStep) (rest : List PBCatcher.ProofStep)
    proved contras (hnot : ∀ kind its, item = .scope kind its → False) :
    processScopedItems execV goalOf strictId strictPrem scopePrem s (item :: rest) proved contras =
      match processGoalItems execV goalOf strictId strictPrem none s [item] proved contras with
      | none => none
      | some (st', proved', contras') =>
        processScopedItems execV goalOf strictId strictPrem scopePrem st' rest proved' contras' := by
  cases item
  all_goals first
    | (exfalso; exact hnot _ _ rfl)
    | rfl

/-- The fast `processFRedItems` on an item that is not a closed `proofgoal`. -/
theorem processFRedItems_cons_otherF
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (goalOf : String → Option Constr) (s : FBoolCheckState) (item : PBCatcher.ProofStep)
    (rest : List PBCatcher.ProofStep) (proved : List (String × Constr))
    (hnot : ∀ gid steps hh, item = .proofgoal gid steps (some hh) → False) :
    processFRedItems execF goalOf s (item :: rest) proved =
      if isLStep item then
        match execF s [item] with
        | some st' => processFRedItems execF goalOf st' rest proved
        | none => none
      else none := by
  cases item
  all_goals first
    | (exfalso; exact hnot _ _ _ rfl)
    | rfl
    | skip
  rename_i gid steps hh
  cases hh with
  | none => rfl
  | some hh => exact (hnot _ _ _ rfl).elim

theorem processFGoalItems_cons_otherF
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (cur : Option PBCatcher.ScopeKind) (s : FBoolCheckState)
    (item : PBCatcher.ProofStep) (rest : List PBCatcher.ProofStep) proved contras
    (hnot : ∀ gid steps hh, item = .proofgoal gid steps (some hh) → False) :
    processFGoalItems execF goalOf strictId strictPrem cur s (item :: rest) proved contras =
      if isLStep item then
        match execF s [item] with
        | some st' => processFGoalItems execF goalOf strictId strictPrem cur st' rest proved contras
        | none => none
      else none := by
  cases item
  all_goals first
    | (exfalso; exact hnot _ _ _ rfl)
    | rfl
    | skip
  rename_i gid steps hh
  cases hh with
  | none => rfl
  | some hh => exact (hnot _ _ _ rfl).elim

theorem processFScopedItems_cons_otherF
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (scopePrem : PBCatcher.ScopeKind → Option (List Constr))
    (s : FBoolCheckState) (item : PBCatcher.ProofStep) (rest : List PBCatcher.ProofStep)
    proved contras (hnot : ∀ kind its, item = .scope kind its → False) :
    processFScopedItems execF goalOf strictId strictPrem scopePrem s (item :: rest) proved contras =
      match processFGoalItems execF goalOf strictId strictPrem none s [item] proved contras with
      | none => none
      | some (st', proved', contras') =>
        processFScopedItems execF goalOf strictId strictPrem scopePrem st' rest proved' contras' := by
  cases item
  all_goals first
    | (exfalso; exact hnot _ _ rfl)
    | rfl

theorem processRedItems_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    (goalOf : String → Option Constr) :
    ∀ (items : List PBCatcher.ProofStep) (fs : FBoolCheckState) (s : BoolCheckState)
      (proved : List (String × Constr)), StateRel fs s →
      OptRel PRel (processFRedItems execF goalOf fs items proved)
        (processRedItems execV goalOf s items proved) := by
  intro items
  induction items with
  | nil => intro fs s proved h; exact ⟨h, rfl⟩
  | cons item rest ih =>
    intro fs s proved h
    by_cases hpg : ∃ gid steps hh, item = .proofgoal gid steps (some hh)
    · obtain ⟨gid, steps, hh, rfl⟩ := hpg
      simp only [processFRedItems, processRedItems]
      cases steps.any innerStepForbidden <;>
        simp only [if_true, if_false, Bool.false_eq_true, OptRel]
      cases goalOf gid with
      | none => trivial
      | some G =>
        simp only
        rcases (hsim _ _ steps.toList (h.negGoal G)).cases with
          ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
        · rw [hF, hV]; trivial
        · rw [hF, hV]
          simp only
          have hmono := hm _ _ _ hF
          simp only at hmono
          rcases DBRel.cases hab.db hh with ⟨hf, hv⟩ | ⟨d, hf, hv⟩
          · rw [hf, hv]; trivial
          · rw [hf, hv]
            simp only
            rw [isContra_eq]
            cases (fromFConstr d).isContra <;>
              simp only [Bool.false_eq_true, if_false, if_true]
            exact ih _ _ _ (h.bump (by omega) hab.nextId)
    · have hnot : ∀ gid steps hh, item = .proofgoal gid steps (some hh) → False :=
        fun gid steps hh he => hpg ⟨gid, steps, hh, he⟩
      rw [processFRedItems_cons_otherF execF goalOf fs item rest proved hnot,
        processRedItems_cons_other execV goalOf s item rest proved hnot]
      cases isLStep item <;> simp only [if_true, if_false, Bool.false_eq_true, OptRel]
      rcases (hsim fs s [item] h).cases with ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
      · rw [hF, hV]; trivial
      · rw [hF, hV]
        exact ih _ _ _ hab

theorem processGoalItems_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (cur : Option PBCatcher.ScopeKind) :
    ∀ (items : List PBCatcher.ProofStep) (fs : FBoolCheckState) (s : BoolCheckState)
      proved contras, StateRel fs s →
      OptRel PRel (processFGoalItems execF goalOf strictId strictPrem cur fs items proved contras)
        (processGoalItems execV goalOf strictId strictPrem cur s items proved contras) := by
  intro items
  induction items with
  | nil => intro fs s proved contras h; exact ⟨h, rfl⟩
  | cons item rest ih =>
    intro fs s proved contras h
    by_cases hpg : ∃ gid steps hh, item = .proofgoal gid steps (some hh)
    · obtain ⟨gid, steps, hh, rfl⟩ := hpg
      simp only [processFGoalItems, processGoalItems]
      cases steps.any innerStepForbidden <;>
        simp only [if_true, if_false, Bool.false_eq_true, OptRel]
      cases strictId gid <;> simp only [if_true, if_false, Bool.false_eq_true]
      · cases goalOf gid with
        | none => trivial
        | some G =>
          simp only
          rcases (hsim _ _ steps.toList (h.negGoal G)).cases with
            ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
          · rw [hF, hV]; trivial
          · rw [hF, hV]
            simp only
            have hmono := hm _ _ _ hF
            simp only at hmono
            rcases DBRel.cases hab.db hh with ⟨hf, hv⟩ | ⟨d, hf, hv⟩
            · rw [hf, hv]; trivial
            · rw [hf, hv]
              simp only
              rw [isContra_eq]
              cases (fromFConstr d).isContra <;>
                simp only [Bool.false_eq_true, if_false, if_true]
              exact ih _ _ _ _ (h.bump (by omega) hab.nextId)
      · rcases (hsim _ _ steps.toList (h.insertAll strictPrem)).cases with
          ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
        · rw [hF, hV]; trivial
        · rw [hF, hV]
          simp only
          have hmono := hm _ _ _ hF
          simp only at hmono
          rcases DBRel.cases hab.db hh with ⟨hf, hv⟩ | ⟨d, hf, hv⟩
          · rw [hf, hv]; trivial
          · rw [hf, hv]
            simp only
            rw [isContra_eq]
            cases (fromFConstr d).isContra <;>
              simp only [Bool.false_eq_true, if_false, if_true]
            exact ih _ _ _ _ (h.bump (by omega) hab.nextId)
    · have hnot : ∀ gid steps hh, item = .proofgoal gid steps (some hh) → False :=
        fun gid steps hh he => hpg ⟨gid, steps, hh, he⟩
      rw [processFGoalItems_cons_otherF execF goalOf strictId strictPrem cur fs
        item rest proved contras hnot, processGoalItems_cons_other execV goalOf strictId strictPrem
        cur s item rest proved contras hnot]
      cases isLStep item <;> simp only [if_true, if_false, Bool.false_eq_true, OptRel]
      rcases (hsim fs s [item] h).cases with ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
      · rw [hF, hV]; trivial
      · rw [hF, hV]
        exact ih _ _ _ _ hab

theorem processScopedItems_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (scopePrem : PBCatcher.ScopeKind → Option (List Constr)) :
    ∀ (items : List PBCatcher.ProofStep) (fs : FBoolCheckState) (s : BoolCheckState)
      proved contras, StateRel fs s →
      OptRel PRel
        (processFScopedItems execF goalOf strictId strictPrem scopePrem fs items proved contras)
        (processScopedItems execV goalOf strictId strictPrem scopePrem s items proved contras) := by
  intro items
  induction items with
  | nil => intro fs s proved contras h; exact ⟨h, rfl⟩
  | cons item rest ih =>
    intro fs s proved contras h
    by_cases hpg : ∃ kind its, item = .scope kind its
    · obtain ⟨kind, its, rfl⟩ := hpg
      simp only [processFScopedItems, processScopedItems]
      cases scopePrem kind with
      | none => trivial
      | some prem =>
        simp only
        have hr := processGoalItems_rel execF execV hm hsim goalOf strictId strictPrem (some kind)
          its.toList _ _ proved contras (h.insertAll prem)
        rcases hr.cases with ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
        · rw [hF, hV]; trivial
        · rcases a with ⟨fa, pa, ca⟩
          rcases b with ⟨fb, pb, cb⟩
          rw [hF, hV]
          simp only
          obtain ⟨hab1, hab2⟩ := hab
          simp only [Prod.mk.injEq] at hab2
          obtain ⟨rfl, rfl⟩ := hab2
          have hmono := IndexRefine.processFGoalItems_mono execF hm goalOf strictId strictPrem _
            _ _ _ _ _ _ _ hF
          simp only at hmono
          exact ih _ _ _ _ (h.bump (by omega) hab1.nextId)
    · have hnot : ∀ kind its, item = .scope kind its → False :=
        fun kind its he => hpg ⟨kind, its, he⟩
      rw [processFScopedItems_cons_otherF execF goalOf strictId strictPrem scopePrem fs item rest
        proved contras hnot, processScopedItems_cons_other execV goalOf strictId strictPrem
        scopePrem s item rest proved contras hnot]
      have hr := processGoalItems_rel execF execV hm hsim goalOf strictId strictPrem none
        [item] fs s proved contras h
      rcases hr.cases with ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
      · rw [hF, hV]; trivial
      · rcases a with ⟨fa, pa, ca⟩
        rcases b with ⟨fb, pb, cb⟩
        rw [hF, hV]
        simp only
        obtain ⟨hab1, hab2⟩ := hab
        simp only [Prod.mk.injEq] at hab2
        obtain ⟨rfl, rfl⟩ := hab2
        exact ih _ _ _ _ hab1

/-! ### Redundance checks -/

theorem checkRedundance_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool)
    (goalDbV lookupDbV : Std.HashMap Nat Constr) (hlook : DBRel lookupDb lookupDbV)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat)
    (hgoals : qedHint = none → ∀ proved,
      dbGoalsCoveredF subst (rupNegate C) goalDb lookupDb goalOk fs.occIdx fs.normIdx proved =
        goalDbV.toList.all (fun p => dbGoalCovered subst (rupNegate C) lookupDbV proved p.2)) :
    checkFRedundance execF fs goalDb lookupDb goalOk subst C items qedHint =
      checkRedundance execV s goalDbV lookupDbV subst C items qedHint := by
  unfold checkFRedundance checkRedundance
  simp only
  have hg : redGoalOfF subst C fs.curObj lookupDb = redGoalOf subst C s.curObj lookupDbV := by
    funext gid; rw [h.curObj]; exact redGoalOfF_eq subst C s.curObj hlook gid
  rw [hg]
  have hst1 := h.insert_next _ _ (rupNegateF_toFConstr C) (rupNegateF_inv _ (toFConstr_inv C))
  rcases (processRedItems_rel execF execV hm hsim (redGoalOf subst C s.curObj lookupDbV) items
    _ _ [] hst1).cases with ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
  · rw [hF, hV]
  · rcases a with ⟨fa, pa⟩
    rcases b with ⟨fb, pb⟩
    rw [hF, hV]
    obtain ⟨hab1, hab2⟩ := hab
    simp only at hab1 hab2
    subst hab2
    simp only
    cases qedHint with
    | some cid =>
      simp only
      rcases DBRel.cases hab1.db cid with ⟨hf, hv⟩ | ⟨d, hf, hv⟩
      · simp only [hf, hv, Bool.false_eq_true, if_false]
      · simp only [hf, hv, isContra_eq, hab1.nextId]
    | none =>
      simp only [hgoals rfl, h.curObj, hab1.nextId]

theorem checkRedOrder_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (O : Sat.PB.Dominance.OrderData) (z : List Sat.PB.Literal)
    (goalDb lookupDb freshDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool)
    (goalDbV lookupDbV freshDbV : Std.HashMap Nat Constr) (hlook : DBRel lookupDb lookupDbV)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat)
    (hfresh : qedHint = none →
      domFreshF O.aux fs.occIdx freshDb (normalizeConstr C) fs.curObj subst =
        domFresh O.aux freshDbV (normalizeConstr C) s.curObj subst)
    (hgoals : qedHint = none → ∀ proved,
      dbGoalsCoveredF subst (rupNegate C) goalDb lookupDb goalOk fs.occIdx fs.normIdx proved =
        goalDbV.toList.all (fun p => dbGoalCovered subst (rupNegate C) lookupDbV proved p.2)) :
    checkFRedOrder execF fs O z goalDb lookupDb freshDb goalOk subst C items qedHint =
      checkRedOrder execV s O z goalDbV lookupDbV freshDbV subst C items qedHint := by
  unfold checkFRedOrder checkRedOrder
  have hfr : (qedHint.isNone && (hasScope items || !untouchedOrder z subst) &&
      !domFreshF O.aux fs.occIdx freshDb (normalizeConstr C) fs.curObj subst) =
      (qedHint.isNone && (hasScope items || !untouchedOrder z subst) &&
      !domFresh O.aux freshDbV (normalizeConstr C) s.curObj subst) := by
    cases qedHint with
    | some _ => rfl
    | none => rw [hfresh rfl]
  rw [hfr]
  by_cases hc : (qedHint.isNone && (hasScope items || !untouchedOrder z subst) &&
      !domFresh O.aux freshDbV (normalizeConstr C) s.curObj subst) = true
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]
    simp only
    have hg : (redOrdGoalOf O z subst C fs.curObj fun n => (lookupDb[n]?).map fromFConstr) =
        redOrdGoalOf O z subst C s.curObj (fun n => lookupDbV[n]?) := by
      rw [h.curObj]
      congr 1
      funext n
      exact hlook n
    rw [hg]
    have hst1 := h.insert_next _ _ (rupNegateF_toFConstr C) (rupNegateF_inv _ (toFConstr_inv C))
    rcases (processScopedItems_rel execF execV hm hsim
      (redOrdGoalOf O z subst C s.curObj (fun n => lookupDbV[n]?)) (fun _ => false) []
      (if hasScope items then redScopePrem O z subst else fun _ => none) items
      _ _ [] [] hst1).cases with ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
    · rw [hF, hV]
    · rcases a with ⟨fa, pa, ca⟩
      rcases b with ⟨fb, pb, cb⟩
      rw [hF, hV]
      obtain ⟨hab1, hab2⟩ := hab
      simp only [Prod.mk.injEq] at hab1 hab2
      obtain ⟨rfl, rfl⟩ := hab2
      simp only
      cases qedHint with
      | some cid =>
        simp only
        rcases DBRel.cases hab1.db cid with ⟨hf, hv⟩ | ⟨d, hf, hv⟩
        · simp only [hf, hv, Bool.false_eq_true, if_false]
        · simp only [hf, hv, isContra_eq, hab1.nextId]
      | none =>
        simp only [hgoals rfl, h.curObj, hab1.nextId]

theorem checkRedAny_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (ord ordV : Option (Sat.PB.Dominance.OrderData × List Sat.PB.Literal)) (hord : ord = ordV)
    (goalDb lookupDb freshDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool)
    (goalDbV lookupDbV freshDbV : Std.HashMap Nat Constr) (hlook : DBRel lookupDb lookupDbV)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat)
    (hfresh : qedHint = none → ∀ A,
      domFreshF A fs.occIdx freshDb (normalizeConstr C) fs.curObj subst =
        domFresh A freshDbV (normalizeConstr C) s.curObj subst)
    (hgoals : qedHint = none → ∀ proved,
      dbGoalsCoveredF subst (rupNegate C) goalDb lookupDb goalOk fs.occIdx fs.normIdx proved =
        goalDbV.toList.all (fun p => dbGoalCovered subst (rupNegate C) lookupDbV proved p.2)) :
    checkFRedAny execF fs ord goalDb lookupDb freshDb goalOk subst C items qedHint =
      checkRedAny execV s ordV goalDbV lookupDbV freshDbV subst C items qedHint := by
  subst hord
  unfold checkFRedAny checkRedAny
  cases ord with
  | none =>
    exact checkRedundance_rel execF execV hm hsim h goalDb lookupDb goalOk goalDbV lookupDbV hlook
      subst C items qedHint hgoals
  | some p =>
    rcases p with ⟨O, z⟩
    exact checkRedOrder_rel execF execV hm hsim h O z goalDb lookupDb freshDb goalOk goalDbV
      lookupDbV freshDbV hlook subst C items qedHint (fun hq => hfresh hq O.aux) hgoals

/-! ### Steps with subproofs -/

theorem StateRel.extendIdx {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s) :
    StateRel fs.extendIdx s := by
  have hi := IndexRefine.IdxInv.extendIdx h.idx
  obtain ⟨o, n, c, he⟩ := IndexRefine.extendIdx_shape fs
  rw [he] at hi ⊢
  exact { h with idx := hi }

theorem StateRel.condExt {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (b : Bool) : StateRel (if b = true then fs.extendIdx else fs) s := by
  cases b
  · exact h
  · exact h.extendIdx

theorem DBRel_filter2 {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (h : DBRel fdb db) (p q : Nat → Bool) (hpq : ∀ id, p id = q id) :
    DBRel (fdb.filter fun id _ => p id) (db.filter fun id _ => q id) := by
  have : (fun id (_ : Constr) => q id) = (fun id _ => p id) := funext fun id => funext fun _ => (hpq id).symm
  rw [this]
  exact DBRel_filter h p

theorem filter_core_eq {A B : Std.HashSet Nat} (h : CoreEq A B) :
    (fun id (_ : Constr) => A.contains id) = (fun id _ => B.contains id) :=
  funext fun id => funext fun _ => h id

/-- `red` (and `strengthening red`). -/
theorem redStep_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (constr : PBCatcher.OPBConstr) (substPairs : List (String × String))
    (items : List PBCatcher.ProofStep) (qedHint : Option Nat) :
    OptRel StateRel (redFStep execF fs constr substPairs items qedHint)
      (redStep execV s constr substPairs items qedHint) := by
  unfold redFStep redStep
  cases PBCatcher.opbConstrToPB constr with
  | error _ => trivial
  | ok C =>
    simp only
    have e : PBCatcher.parseSubstPairs substPairs fs.numVars =
        PBCatcher.parseSubstPairs substPairs s.numVars := by rw [h.numVars]
    rw [e]
    cases PBCatcher.parseSubstPairs substPairs s.numVars with
    | error _ => trivial
    | ok subst =>
      simp only
      have hcov : qedHint = none → IndexRefine.IdxCovers
          (if qedHint.isNone = true then fs.extendIdx else fs).occIdx
          (if qedHint.isNone = true then fs.extendIdx else fs).normIdx
          (if qedHint.isNone = true then fs.extendIdx else fs).db := by
        intro hq; subst hq
        exact IndexRefine.extendIdx_covers fs h.idx
      have hst' := h.condExt qedHint.isNone
      generalize (if qedHint.isNone = true then fs.extendIdx else fs) = st at hcov hst'
      have heq : checkFRedAny execF st st.ord st.db st.db st.db
          (if st.s2c = true then fun id => st.coreIds.contains id else fun _ => true) subst C
          items qedHint =
          checkRedAny execV s s.ord
            (if s.s2c = true then s.db.filter fun id _ => s.coreIds.contains id else s.db)
            s.db s.db subst C items qedHint := by
        apply checkRedAny_rel execF execV hm hsim hst' _ _ hst'.ord _ _ _ _ _ _ _ hst'.db
        · intro hq A
          rw [IndexRefine.domFreshF_state st (hcov hq) st.db (IndexRefine.SubMap.refl _) s.db
            hst'.db hst'.inv.wf, hst'.curObj]
        · intro hq proved
          rw [IndexRefine.dbGoalsCoveredF_red st (hcov hq) s.db hst'.db hst'.inv,
            hst'.s2c, filter_core_eq hst'.core]
      rw [heq]
      rcases hr : checkRedAny execV s s.ord
          (if s.s2c = true then s.db.filter fun id _ => s.coreIds.contains id else s.db)
          s.db s.db subst C items qedHint with _ | fid
      · trivial
      · simp only [OptRel]
        have hlt := IndexRefine.checkFRedAny_lt execF hm _ _ _ _ _ _ _ _ _ _ _ (heq.trans hr)
        exact { hst' with
          db := DBRel_insert' hst'.db fid (normalizeFConstr_toFConstr C)
          inv := DBInv_insert hst'.inv _ _ (normalizeFConstr_inv _ (toFConstr_inv C))
          idx := IndexRefine.IdxInv.insert_at hst'.idx (Nat.le_of_lt hlt) _
          nextId := rfl
          core := by
            show CoreEq (if st.s2c = true then st.coreIds.insert fid else st.coreIds)
              (if s.s2c = true then s.coreIds.insert fid else s.coreIds)
            rw [hst'.s2c]
            cases s.s2c
            · exact hst'.core
            · exact hst'.core.insert fid }

/-- Checked deletion. -/
theorem delcCheckedStep_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (ids : List Nat) (substPairs : List (String × String))
    (sub : Option (Array PBCatcher.ProofStep × Option Nat)) :
    OptRel StateRel (delcCheckedFStep execF fs ids substPairs sub)
      (delcCheckedStep execV s ids substPairs sub) := by
  rcases ids with _ | ⟨did, _ | ⟨d2, ids⟩⟩ <;> rcases sub with _ | ⟨items, qedHint⟩ <;>
    simp only [delcCheckedFStep, delcCheckedStep, OptRel]
  have e : PBCatcher.parseSubstPairs substPairs fs.numVars =
      PBCatcher.parseSubstPairs substPairs s.numVars := by rw [h.numVars]
  rw [e]
  cases PBCatcher.parseSubstPairs substPairs s.numVars with
  | error _ => trivial
  | ok subst =>
    simp only
    have e1 : (fs.s2c && qedHint.isNone) = (s.s2c && qedHint.isNone) := by rw [h.s2c]
    have e2 : (!fs.coreIds.contains did) = (!s.coreIds.contains did) := by rw [h.core did]
    rw [e1, e2]
    by_cases c1 : (s.s2c && qedHint.isNone) = true
    · rw [if_pos c1, if_pos c1]; trivial
    rw [if_neg c1, if_neg c1]
    by_cases c2 : (!s.coreIds.contains did) = true
    · rw [if_pos c2, if_pos c2]; trivial
    rw [if_neg c2, if_neg c2]
    rcases DBRel.cases h.db did with ⟨hf, hv⟩ | ⟨D, hf, hv⟩
    · simp only [hf, hv]
    · simp only [hf, hv]
      have hcov : qedHint = none → IndexRefine.IdxCovers
          (if qedHint.isNone = true then fs.extendIdx else fs).occIdx
          (if qedHint.isNone = true then fs.extendIdx else fs).normIdx
          (if qedHint.isNone = true then fs.extendIdx else fs).db := by
        intro hq; subst hq
        exact IndexRefine.extendIdx_covers fs h.idx
      have hst' := h.condExt qedHint.isNone
      generalize (if qedHint.isNone = true then fs.extendIdx else fs) = st at hcov hst'
      have hsubF : IndexRefine.SubMap ((st.db.erase did).filter fun id _ =>
          (st.coreIds.erase did).contains id) st.db :=
        (IndexRefine.SubMap.filter _ _).trans (IndexRefine.SubMap.erase _ _)
      have hst0 : StateRel { st with
            db := (st.db.erase did).filter fun id _ => (st.coreIds.erase did).contains id
            coreIds := st.coreIds.erase did
            coreOnly := true }
          { s with
            db := (s.db.erase did).filter fun id _ => (s.coreIds.erase did).contains id
            coreIds := s.coreIds.erase did
            coreOnly := true } :=
        { hst' with
          db := DBRel_filter2 (DBRel_erase hst'.db did) _ _ (hst'.core.erase did)
          inv := DBInv_filter (DBInv_erase hst'.inv did) _
          idx := IndexRefine.IdxInv.restrict hst'.idx hsubF
          core := hst'.core.erase did
          coreOnly := rfl }
      have heq := checkRedAny_rel execF execV hm hsim hst0 st.ord s.ord hst'.ord
        ((st.db.erase did).filter fun id _ => (st.coreIds.erase did).contains id)
        ((st.db.erase did).filter fun id _ => (st.coreIds.erase did).contains id)
        (st.db.erase did) (fun _ => true)
        ((s.db.erase did).filter fun id _ => (s.coreIds.erase did).contains id)
        ((s.db.erase did).filter fun id _ => (s.coreIds.erase did).contains id)
        (s.db.erase did) hst0.db subst (fromFConstr D) items.toList qedHint
        (fun hq A => by
          rw [IndexRefine.domFreshF_state st (hcov hq) (st.db.erase did)
            (IndexRefine.SubMap.erase _ _) (s.db.erase did) (DBRel_erase hst'.db did)
            (DBInv_erase hst'.inv did).wf, hst'.curObj])
        (fun hq proved => by
          have := IndexRefine.dbGoalsCoveredF_delc st (hcov hq) s.db hst'.db hst'.inv did subst
            (rupNegate (fromFConstr D)) proved
          rw [filter_core_eq (hst'.core.erase did)] at this
          exact this)
      rw [heq]
      rcases hr : checkRedAny execV
          { s with
            db := (s.db.erase did).filter fun id _ => (s.coreIds.erase did).contains id
            coreIds := s.coreIds.erase did
            coreOnly := true } s.ord
          ((s.db.erase did).filter fun id _ => (s.coreIds.erase did).contains id)
          ((s.db.erase did).filter fun id _ => (s.coreIds.erase did).contains id)
          (s.db.erase did) subst (fromFConstr D) items.toList qedHint with _ | fid
      · trivial
      · simp only []
        have hlt := IndexRefine.checkFRedAny_lt execF hm _ _ _ _ _ _ _ _ _ _ _ (heq.trans hr)
        simp only at hlt
        exact { hst' with
          db := DBRel_erase hst'.db did
          inv := DBInv_erase hst'.inv did
          idx := IndexRefine.IdxInv.of_fields
            ((IndexRefine.IdxInvC.submap hst'.idx (IndexRefine.SubMap.erase _ _)).bump
              (Nat.le_of_lt hlt)) _ rfl rfl rfl rfl rfl
          core := hst'.core.erase did
          nextId := rfl }

/-- The dominance check. -/
theorem checkDominance_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (O : Sat.PB.Dominance.OrderData) (z : List Sat.PB.Literal)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat)
    (hgoals : qedHint = none → ∀ proved,
      dbGoalsCoveredDomF subst (rupNegate C) fs.db fs.db (fun id => fs.coreIds.contains id)
          fs.occIdx fs.normIdx proved =
        (s.db.filter fun id _ => s.coreIds.contains id).toList.all
          (fun p => dbGoalCoveredDom subst (rupNegate C)
            (s.db.filter fun id _ => s.coreIds.contains id) s.db proved p.2)) :
    checkFDominance execF fs O z subst C items qedHint =
      checkDominance execV s O z subst C items qedHint := by
  unfold checkFDominance checkDominance
  simp only
  have hg : (domGoalOf O z subst fs.curObj fun n => (fs.db[n]?).map fromFConstr) =
      domGoalOf O z subst s.curObj (fun n => s.db[n]?) := by
    rw [h.curObj]
    congr 1
    funext n
    exact h.db n
  rw [hg]
  have hst1 := h.insert_next _ _ (rupNegateF_toFConstr C) (rupNegateF_inv _ (toFConstr_inv C))
  rcases (processScopedItems_rel execF execV hm hsim
    (domGoalOf O z subst s.curObj (fun n => s.db[n]?)) (domStrictId O.defs.length)
    (O.defs.map (substGoal (Sat.PB.Dominance.sigmaGeq O z subst))) (domScopePrem O z subst) items
    _ _ [] [] hst1).cases with ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
  · rw [hF, hV]
  · rcases a with ⟨fa, pa, ca⟩
    rcases b with ⟨fb, pb, cb⟩
    rw [hF, hV]
    obtain ⟨hab1, hab2⟩ := hab
    simp only [Prod.mk.injEq] at hab1 hab2
    obtain ⟨rfl, rfl⟩ := hab2
    simp only
    cases qedHint with
    | some cid =>
      simp only
      rcases DBRel.cases hab1.db cid with ⟨hf, hv⟩ | ⟨d, hf, hv⟩
      · simp only [hf, hv, Bool.false_eq_true, if_false]
      · simp only [hf, hv, isContra_eq, hab1.nextId]
    | none =>
      simp only [hgoals rfl, h.curObj, hab1.nextId]

/-- `dom` (and `strengthening dom`). -/
theorem domStep_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (constr : PBCatcher.OPBConstr) (substPairs : List (String × String))
    (items : List PBCatcher.ProofStep) (qedHint : Option Nat) :
    OptRel StateRel (domFStep execF fs constr substPairs items qedHint)
      (domStep execV s constr substPairs items qedHint) := by
  unfold domFStep domStep
  have e : fs.ord = s.ord := h.ord
  rw [e]
  rcases hso : s.ord with _ | ⟨O, z⟩
  · trivial
  · simp only
    cases PBCatcher.opbConstrToPB constr with
    | error _ => trivial
    | ok C =>
      simp only
      have e : PBCatcher.parseSubstPairs substPairs fs.numVars =
          PBCatcher.parseSubstPairs substPairs s.numVars := by rw [h.numVars]
      rw [e]
      cases PBCatcher.parseSubstPairs substPairs s.numVars with
      | error _ => trivial
      | ok subst =>
        simp only
        have hcov := IndexRefine.extendIdx_covers fs h.idx
        have hst' := h.extendIdx
        have hord : fs.extendIdx.ord = some (O, z) := hst'.ord.trans hso
        generalize fs.extendIdx = st at hcov hst' hord
        have hfr : domFreshF O.aux st.occIdx st.db (normalizeConstr C) st.curObj subst =
            domFresh O.aux s.db (normalizeConstr C) s.curObj subst := by
          rw [IndexRefine.domFreshF_state st hcov st.db (IndexRefine.SubMap.refl _) s.db
            hst'.db hst'.inv.wf, hst'.curObj]
        rw [hfr]
        by_cases c1 : (!domFresh O.aux s.db (normalizeConstr C) s.curObj subst) = true
        · rw [if_pos c1, if_pos c1]; trivial
        rw [if_neg c1, if_neg c1]
        have heq := checkDominance_rel execF execV hm hsim hst' O z subst C items qedHint
          (fun _ proved => by
            rw [IndexRefine.dbGoalsCoveredDomF_dom st hcov s.db hst'.db hst'.inv,
              filter_core_eq hst'.core])
        rw [heq]
        rcases hr : checkDominance execV s O z subst C items qedHint with _ | fid
        · trivial
        · simp only [OptRel]
          have hlt := IndexRefine.checkFDominance_lt execF hm _ _ _ _ _ _ _ _ (heq.trans hr)
          exact { hst' with
            db := DBRel_insert' hst'.db fid (normalizeFConstr_toFConstr C)
            inv := DBInv_insert hst'.inv _ _ (normalizeFConstr_inv _ (toFConstr_inv C))
            idx := IndexRefine.IdxInv.insert_at hst'.idx (Nat.le_of_lt hlt) _
            nextId := rfl
            ord := hord
            core := by
              show CoreEq (if st.s2c = true then st.coreIds.insert fid else st.coreIds)
                (if s.s2c = true then s.coreIds.insert fid else s.coreIds)
              rw [hst'.s2c]
              cases s.s2c
              · exact hst'.core
              · exact hst'.core.insert fid }

/-- `obju` with its subproof. -/
theorem objuStep_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (kind : PBCatcher.ObjUpdateKind) (pobj : PBCatcher.ProofObjective)
    (items : List PBCatcher.ProofStep) (qedHint : Option Nat) :
    OptRel StateRel (objuFStep execF fs kind pobj items qedHint)
      (objuStep execV s kind pobj items qedHint) := by
  unfold objuFStep objuStep
  have e : (!fs.hasObj || qedHint.isSome) = (!s.hasObj || qedHint.isSome) := by rw [h.hasObj]
  rw [e]
  by_cases c1 : (!s.hasObj || qedHint.isSome) = true
  · rw [if_pos c1, if_pos c1]; trivial
  rw [if_neg c1, if_neg c1]
  cases proofObjToPB pobj with
  | error _ => trivial
  | ok po =>
    simp only
    have hst0 : StateRel
        { fs with
          db := fs.db.filter (fun id _ => fs.coreIds.contains id)
          coreOnly := true }
        { s with
          db := s.db.filter (fun id _ => s.coreIds.contains id)
          coreOnly := true } :=
      { h with
        db := DBRel_filter2 h.db _ _ h.core
        inv := DBInv_filter h.inv _
        idx := IndexRefine.IdxInv.restrict h.idx (IndexRefine.SubMap.filter _ _)
        coreOnly := rfl }
    rw [h.curObj, h.curOffset] at hst0 ⊢
    rcases (processRedItems_rel execF execV hm hsim _ items _ _ [] hst0).cases with
      ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
    · rw [hF, hV]; trivial
    · rcases a with ⟨fa, pa⟩
      rcases b with ⟨fb, pb⟩
      rw [hF, hV]
      obtain ⟨hab1, hab2⟩ := hab
      simp only at hab1 hab2
      subst hab2
      simp only
      have hmono := IndexRefine.processFRedItems_mono execF hm _ _ _ _ _ _ hF
      simp only at hmono
      split
      · simp only [OptRel]
        exact { h with
          idx := IndexRefine.IdxInv.bump h.idx hmono
          curObj := rfl
          curOffset := rfl
          nextId := hab1.nextId }
      · trivial

/-- `load_order NAME lits`. -/
theorem loadOrderStep_rel {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (name : String) (lits : List PBCatcher.OPBLit) :
    OptRel StateRel (loadOrderFStep fs name lits) (loadOrderStep s name lits) := by
  unfold loadOrderFStep loadOrderStep
  have e : findOrder name fs.orders = findOrder name s.orders := by rw [h.orders]
  rw [e]
  cases findOrder name s.orders with
  | none => trivial
  | some O =>
    simp only
    cases lits.mapM PBCatcher.opbLitToPB with
    | error _ => trivial
    | ok z =>
      simp only
      cases loadOrderOk O z <;> simp only [OptRel, Bool.false_eq_true, if_false, if_true]
      exact { h with core := CoreEq.allIds h.db, ord := rfl }

theorem StateRel.withLocalDb {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (fdb : Std.HashMap Nat FConstr) (db : Std.HashMap Nat Constr) (n : Nat)
    (hdb : DBRel fdb db) (hinv : DBInv fdb) (hlt : ∀ (id : Nat) c, fdb[id]? = some c → id < n) :
    StateRel (fs.withLocalDb fdb n) (s.withLocalDb db n) :=
  { h with
    db := hdb
    inv := hinv
    idx := IndexRefine.IdxInv.withLocalDb fs fdb n hlt
    core := fun _ => rfl
    curObj := rfl
    curOffset := rfl
    coreOnly := rfl
    nextId := rfl
    s2c := rfl
    ord := rfl }

/-- An order proof block. -/
theorem checkOrderProof_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (start : Nat) (prem goals : List Constr) (items : List PBCatcher.ProofStep) :
    checkOrderProofF execF fs start prem goals items = checkOrderProof execV s start prem goals items := by
  unfold checkOrderProofF checkOrderProof
  have hloc := h.withLocalDb (mkFDBRec prem start) (mkDBRec prem start) (start + prem.length)
    (mkFDBRec_rel prem start).1 (mkFDBRec_rel prem start).2 (IndexRefine.mkFDBRec_lt prem start)
  rcases (processRedItems_rel execF execV hm hsim (hashGoalOf goals) items _ _ [] hloc).cases with
    ⟨hF, hV⟩ | ⟨a, b, hF, hV, hab⟩
  · rw [hF, hV]
  · rcases a with ⟨fa, pa⟩
    rcases b with ⟨fb, pb⟩
    rw [hF, hV]
    obtain ⟨hab1, hab2⟩ := hab
    simp only at hab1 hab2
    subst hab2
    simp only [hab1.nextId]

/-- The spec block of `def_order`. -/
theorem checkSpecChain_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV) (aux : List Nat) :
    ∀ (items : List PBCatcher.ProofStep) (fs : FBoolCheckState) (s : BoolCheckState),
      StateRel fs s → checkSpecChainF execF aux fs items = checkSpecChain execV aux s items := by
  intro items
  induction items with
  | nil => intro fs s _; rfl
  | cons item rest ih =>
    intro fs s h
    simp only [checkSpecChainF, checkSpecChain]
    cases specRedOf item with
    | none => rfl
    | some q =>
      rcases q with ⟨constr, pairs, its, qedHint⟩
      simp only
      cases PBCatcher.opbConstrToPB constr with
      | error _ => rfl
      | ok C =>
        simp only
        have e : PBCatcher.parseSubstPairs pairs fs.numVars =
            PBCatcher.parseSubstPairs pairs s.numVars := by rw [h.numVars]
        rw [e]
        cases PBCatcher.parseSubstPairs pairs s.numVars with
        | error _ => rfl
        | ok subst =>
          simp only
          by_cases c1 : (!(subst.all fun p => decide (p.1 ∈ aux))) = true
          · rw [if_pos c1, if_pos c1]
          rw [if_neg c1, if_neg c1]
          have hcov : qedHint = none → IndexRefine.IdxCovers
              (if qedHint.isNone = true then fs.extendIdx else fs).occIdx
              (if qedHint.isNone = true then fs.extendIdx else fs).normIdx
              (if qedHint.isNone = true then fs.extendIdx else fs).db := by
            intro hq; subst hq
            exact IndexRefine.extendIdx_covers fs h.idx
          have hst' := h.condExt qedHint.isNone
          generalize (if qedHint.isNone = true then fs.extendIdx else fs) = st at hcov hst'
          have heq := checkRedundance_rel execF execV hm hsim hst' st.db st.db (fun _ => true)
            s.db s.db hst'.db subst C its qedHint
            (fun hq proved => IndexRefine.dbGoalsCoveredF_eq_all subst _ st.db st.db s.db s.db
              st.occIdx st.normIdx proved hst'.db hst'.inv.wf (hcov hq).occ_cov hst'.db
              hst'.inv (hcov hq).key_cov (hcov hq).key_auth)
          rw [heq]
          rcases hr : checkRedundance execV s s.db s.db subst C its qedHint with _ | fid
          · rfl
          · simp only
            have hlt := IndexRefine.checkFRedundance_lt execF hm _ _ _ _ _ _ _ _ _ (heq.trans hr)
            have hnext : StateRel
                { st with db := st.db.insert fid (normalizeFConstr (toFConstr C)), nextId := fid + 1 }
                { s with db := s.db.insert fid (normalizeConstr C), nextId := fid + 1 } :=
              { hst' with
                db := DBRel_insert' hst'.db fid (normalizeFConstr_toFConstr C)
                inv := DBInv_insert hst'.inv _ _ (normalizeFConstr_inv _ (toFConstr_inv C))
                idx := IndexRefine.IdxInv.insert_at hst'.idx (Nat.le_of_lt hlt) _
                nextId := rfl }
            rw [ih _ _ hnext]
            cases checkSpecChain execV aux
              { s with db := s.db.insert fid (normalizeConstr C), nextId := fid + 1 } rest <;> rfl

/-- `def_order`. -/
theorem defOrderStep_rel
    (execF : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (execV : BoolCheckState → List PBCatcher.ProofStep → Option BoolCheckState)
    (hm : IndexRefine.ExecMono execF) (hsim : ExecSim execF execV)
    {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (od : PBCatcher.OrderDef PBCatcher.ProofStep) :
    OptRel StateRel (defOrderFStep execF fs od) (defOrderStep execV s od) := by
  unfold defOrderFStep defOrderStep
  cases od.transitivity with
  | none => trivial
  | some t =>
    cases od.reflexivity with
    | none => trivial
    | some refl =>
      simp only
      cases od.defConstrs.mapM PBCatcher.opbConstrToPB with
      | error _ => trivial
      | ok defs0 =>
        simp only
        have hloc := h.withLocalDb {} {} 1 (fun id => by simp) (fun id c hc => by simp at hc)
          (fun id c hc => by simp at hc)
        rw [checkSpecChain_rel execF execV hm hsim od.aux _ _ _ hloc]
        cases checkSpecChain execV od.aux (s.withLocalDb {} 1) (od.spec.getD #[]).toList with
        | none => trivial
        | some steps =>
          simp only
          split
          · trivial
          · rw [checkOrderProof_rel execF execV hm hsim h]
            cases checkOrderProof execV s 1 _ _ t.proof.toList with
            | none => trivial
            | some tid =>
              simp only
              rw [checkOrderProof_rel execF execV hm hsim h]
              cases checkOrderProof execV s tid _ _ refl.toList with
              | none => trivial
              | some _ =>
                simp only [OptRel]
                exact { h with orders := by simp only [h.orders] }

/-! ### Per-step simulation -/

theorem stepF_rel (fuel : Nat)
    (ihf : ∀ n, n < fuel → ExecSim (execFStepsFuel n) (execStepsFuel n))
    (fs : FBoolCheckState) (s : BoolCheckState) (h : StateRel fs s)
    (step : PBCatcher.ProofStep) :
    OptRel StateRel (stepF fuel fs step) (stepV fuel s step) := by
  cases step with
  | formulaSize n =>
    simp only [stepF, stepV, h.formulaSize]
    cases (s.formulaSize != n) <;> simp only [OptRel, Bool.false_eq_true, if_false, if_true]
    exact h
  | pol ops =>
    simp only [stepF, stepV]
    obtain ⟨heq, hinv⟩ := execFPolRPNBool_norm ops fs.db s.db h.db h.inv
    revert heq hinv
    cases execFPolRPNBool ops fs.db <;> cases execPolRPNBool ops s.db <;> intro heq hinv <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at heq <;>
      simp only [OptRel]
    exact h.insert_next _ _ heq (hinv _ rfl)
  | rup constr hints =>
    simp only [stepF, stepV]
    cases PBCatcher.opbConstrToPB constr with
    | error _ => trivial
    | ok c =>
      simp only
      have e : verifyFRupBool (rupNegateF (toFConstr c)) hints fs.db fs.numVars =
          verifyRupBool (rupNegate c) hints s.db s.numVars := by
        rw [rup_step_eq c hints h.db h.inv, h.numVars]
      rw [e]
      cases verifyRupBool (rupNegate c) hints s.db s.numVars <;>
        simp only [OptRel, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      exact h.insert_next _ _ (normalizeFConstr_toFConstr c) (normalizeFConstr_inv _ (toFConstr_inv c))
  | ia constr premise =>
    simp only [stepF, stepV]
    cases premise with
    | none => trivial
    | some pid =>
      simp only
      have hp := h.db pid
      cases hf : fs.db[pid]? <;> cases hv : s.db[pid]? <;> rw [hf, hv] at hp <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hp <;>
        simp only [OptRel]
      rename_i S _
      subst hp
      cases PBCatcher.opbConstrToPB constr with
      | error _ => trivial
      | ok T0 =>
        simp only
        rw [impliesSyntacticF_ia S (h.inv pid S hf) T0]
        cases impliesSyntactic (normalizeConstr (fromFConstr S)) (normalizeConstr T0) <;>
          simp only [Bool.false_eq_true, if_false, if_true]
        exact h.insert_next _ _ (normalizeFConstr_toFConstr T0)
          (normalizeFConstr_inv _ (toFConstr_inv T0))
  | deld ids =>
    simp only [stepF, stepV]
    have e : (ids.any fs.coreIds.contains || (fs.coreOnly && ids.any fs.db.contains)) =
        (ids.any s.coreIds.contains || (s.coreOnly && ids.any s.db.contains)) := by
      rw [h.core.contains_eq, h.coreOnly, DBRel_contains_eq h.db]
    rw [e]
    cases (ids.any s.coreIds.contains || (s.coreOnly && ids.any s.db.contains)) <;>
      simp only [OptRel, Bool.false_eq_true, if_false, if_true]
    exact { h with
      db := DBRel_foldl_erase h.db ids
      inv := DBInv_foldl_erase h.inv ids
      idx := IndexRefine.IdxInv.restrict h.idx (IndexRefine.SubMap.foldl_erase ids fs.db)
      core := CoreEq.foldl_erase ids h.core }
  | delc ids =>
    simp only [stepF, stepV]
    have e : ((fs.ord.isSome || fs.s2c) && !allCoreF fs) = ((s.ord.isSome || s.s2c) && !allCore s) := by
      rw [h.ord, h.s2c, allCoreF_eq h]
    rw [e]
    cases ((s.ord.isSome || s.s2c) && !allCore s) <;>
      simp only [OptRel, Bool.false_eq_true, if_false, if_true]
    exact { h with
      db := DBRel_foldl_erase h.db ids
      inv := DBInv_foldl_erase h.inv ids
      idx := IndexRefine.IdxInv.restrict h.idx (IndexRefine.SubMap.foldl_erase ids fs.db)
      core := CoreEq.foldl_erase ids h.core
      chk := rfl }
  | core ids =>
    simp only [stepF, stepV]
    have e : ids.all fs.db.contains = ids.all s.db.contains := by rw [DBRel_contains_eq h.db]
    rw [e]
    cases (ids.all s.db.contains) <;>
      simp only [OptRel, Bool.false_eq_true, if_false, if_true]
    exact { h with core := CoreEq.foldl_insert ids h.core }
  | coreRange lo hi =>
    simp only [stepF, stepV, OptRel]
    exact { h with core := CoreEq.foldl_if_keys h.db _ h.core }
  | strengtheningToCore on =>
    simp only [stepF, stepV]
    cases on <;> simp only [OptRel, Bool.false_eq_true, if_false, if_true]
    · exact { h with s2c := rfl }
    · exact { h with core := CoreEq.allIds h.db, s2c := rfl }
  | loadOrder name lits =>
    cases name with
    | none =>
      simp only [stepF, stepV]
      have e : fs.ord.isSome = s.ord.isSome := by rw [h.ord]
      rw [e]
      cases s.ord.isSome <;> simp only [OptRel, Bool.false_eq_true, if_false, if_true]
      exact { h with ord := rfl }
    | some name => exact loadOrderStep_rel h name lits
  | conclusion id =>
    simp only [stepF, stepV]
    have hp := h.db id
    cases hf : fs.db[id]? <;> cases hv : s.db[id]? <;> rw [hf, hv] at hp <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hp <;>
      simp only [OptRel]
    subst hp
    rw [isContra_eq]
    cases (fromFConstr _).isContra <;> simp only [Bool.false_eq_true, if_false, if_true]

    exact h
  | sol lits value =>
    simp only [stepF, stepV]
    have e : checkSolutionValsF fs.origConstrs fs.objective fs.curObj lits =
        checkSolutionVals s.origConstrs s.objective s.curObj lits := by
      rw [checkSolutionValsF_eq, h.origConstrs, h.objective, h.curObj]
    rw [e]
    cases checkSolutionVals s.origConstrs s.objective s.curObj lits with
    | none => trivial
    | some p =>
      rcases p with ⟨bo, bc⟩
      simp only
      have e2 : solValueOk fs.curOffset bc value = solValueOk s.curOffset bc value := by
        rw [h.curOffset]
      rw [e2]
      cases solValueOk s.curOffset bc value <;>
        simp only [OptRel, Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true]
      exact { h with
        best := by simp only [h.best, h.curOffset]
        bestWit := by simp only [h.bestWit, h.chk, h.offset] }
  | soli lits value =>
    simp only [stepF, stepV]
    have e : checkSolutionValsF fs.origConstrs fs.objective fs.curObj lits =
        checkSolutionVals s.origConstrs s.objective s.curObj lits := by
      rw [checkSolutionValsF_eq, h.origConstrs, h.objective, h.curObj]
    rw [e]
    cases checkSolutionVals s.origConstrs s.objective s.curObj lits with
    | none => trivial
    | some p =>
      rcases p with ⟨bo, bc⟩
      simp only
      have e2 : solValueOk fs.curOffset bc value = solValueOk s.curOffset bc value := by
        rw [h.curOffset]
      rw [e2]
      cases solValueOk s.curOffset bc value <;>
        simp only [OptRel, Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true]
      exact { h with
        db := DBRel_insert2 h.db h.nextId (by rw [fromFConstr_toFConstr, h.curObj])
        inv := DBInv_insert h.inv _ _ (toFConstr_inv _)
        idx := IndexRefine.IdxInv.insert_next h.idx _
        nextId := by simp only [h.nextId]
        best := by simp only [h.best, h.curOffset]
        bestWit := by simp only [h.bestWit, h.chk, h.offset]
        core := by rw [h.nextId]; exact h.core.insert _ }
  | obji v =>
    simp only [stepF, stepV]
    have e : (!fs.hasObj) = (!s.hasObj) := by rw [h.hasObj]
    rw [e]
    cases hb : s.hasObj <;>
      simp only [OptRel, Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true]
    exact { h with
      hasObj := h.hasObj.trans hb
      db := DBRel_insert2 h.db h.nextId (by rw [fromFConstr_toFConstr, h.curObj, h.curOffset])
      inv := DBInv_insert h.inv _ _ (toFConstr_inv _)
      idx := IndexRefine.IdxInv.insert_next h.idx _
      nextId := by simp only [h.nextId]
      best := by simp only [h.best]
      core := by rw [h.nextId]; exact h.core.insert _ }
  | eobj pobj =>
    simp only [stepF, stepV]
    have e : eobjOk fs.hasObj fs.curObj fs.curOffset pobj = eobjOk s.hasObj s.curObj s.curOffset pobj := by
      rw [h.hasObj, h.curObj, h.curOffset]
    rw [e]
    cases eobjOk s.hasObj s.curObj s.curOffset pobj <;>
      simp only [OptRel, Bool.false_eq_true, if_false, if_true]
    exact h
  | obju kind pobj sub =>
    cases sub with
    | none => simp only [stepF, stepV, OptRel]
    | some p =>
      rcases p with ⟨items, qedHint⟩
      cases fuel with
      | zero => trivial
      | succ n =>
        exact objuStep_rel (execFStepsFuel n) (execStepsFuel n) (IndexRefine.execFStepsFuel_mono n)
          (ihf n (Nat.lt_succ_self n)) h _ _ _ _
  | output => exact h
  | conclusionNone => exact h
  | outputClaim _ _ => exact h
  | conclusionSat _ => exact h
  | conclusionBounds _ _ _ _ => exact h
  | proofgoal _ _ _ => trivial
  | scope _ _ => trivial
  | pbc constr innerSteps resultId =>
    simp only [stepF, stepV]
    cases innerSteps.any innerStepForbidden <;>
      simp only [if_true, if_false, Bool.false_eq_true, OptRel]
    cases fuel with
    | zero => trivial
    | succ n =>
      simp only
      cases PBCatcher.opbConstrToPB constr with
      | error _ => trivial
      | ok c =>
        simp only
        by_cases ht : c.degree > c.coeffSum
        · have htF : (toFConstr c).degree > (toFConstr c).coeffSum := by rw [pbc_test_eq c]; exact ht
          rw [if_pos htF, if_pos ht]; trivial
        · have htF : ¬ (toFConstr c).degree > (toFConstr c).coeffSum := by
            rw [pbc_test_eq c]; exact ht
          rw [if_neg htF, if_neg ht]
          have hsub := h.insert_next _ _ (pbc_neg_eq c) (pbc_neg_inv c)
          rcases (ihf n (Nat.lt_succ_self n) _ _ innerSteps.toList hsub).cases with
            ⟨hF, hV⟩ | ⟨finF, finV, hF, hV, hr⟩
          · rw [hF, hV]; trivial
          · rw [hF, hV]
            simp only
            have hmono := IndexRefine.execFStepsFuel_mono n _ _ _ hF
            simp only at hmono
            rcases DBRel.cases hr.db resultId with ⟨hf, hv⟩ | ⟨d, hf, hv⟩
            · rw [hf, hv]; trivial
            · rw [hf, hv]
              simp only
              rw [isContra_eq]
              cases (fromFConstr d).isContra <;>
                simp only [Bool.false_eq_true, if_false, if_true, Bool.not_false,
                  Bool.not_true]
              exact { h with
                db := DBRel_insert2 h.db hr.nextId (normalizeFConstr_toFConstr c)
                inv := DBInv_insert h.inv _ _ (normalizeFConstr_inv _ (toFConstr_inv c))
                idx := IndexRefine.IdxInv.insert_at h.idx (by omega) _
                nextId := by simp only [hr.nextId] }
  | red constr substPairs goals =>
    cases fuel with
    | zero => trivial
    | succ n =>
      exact redStep_rel (execFStepsFuel n) (execStepsFuel n) (IndexRefine.execFStepsFuel_mono n)
        (ihf n (Nat.lt_succ_self n)) h _ _ _ _
  | dom constr substPairs goals =>
    cases fuel with
    | zero => trivial
    | succ n =>
      exact domStep_rel (execFStepsFuel n) (execStepsFuel n) (IndexRefine.execFStepsFuel_mono n)
        (ihf n (Nat.lt_succ_self n)) h _ _ _ _
  | strengthening rule constr substPairs items qedHint =>
    cases rule <;> cases fuel <;> try trivial
    · exact redStep_rel (execFStepsFuel _) (execStepsFuel _) (IndexRefine.execFStepsFuel_mono _)
        (ihf _ (Nat.lt_succ_self _)) h _ _ _ _
    · exact domStep_rel (execFStepsFuel _) (execStepsFuel _) (IndexRefine.execFStepsFuel_mono _)
        (ihf _ (Nat.lt_succ_self _)) h _ _ _ _
  | delcChecked ids substPairs sub =>
    cases fuel with
    | zero => trivial
    | succ n =>
      exact delcCheckedStep_rel (execFStepsFuel n) (execStepsFuel n)
        (IndexRefine.execFStepsFuel_mono n) (ihf n (Nat.lt_succ_self n)) h _ _ _
  | defOrder od =>
    cases fuel with
    | zero => trivial
    | succ n =>
      exact defOrderStep_rel (execFStepsFuel n) (execStepsFuel n)
        (IndexRefine.execFStepsFuel_mono n) (ihf n (Nat.lt_succ_self n)) h od

/-! ### The loop -/

/-- **The fast step loop simulates the verified one**: from related states,
both loops fail, or both succeed with related final states. -/
theorem execStepsFuel_rel : ∀ (fuel : Nat), ExecSim (execFStepsFuel fuel) (execStepsFuel fuel) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ihf =>
  intro fs s steps h
  induction steps generalizing fs s with
  | nil =>
    rw [execFStepsFuel.eq_def, execStepsFuel.eq_def]
    exact h
  | cons step rest ih =>
    rw [execFStepsFuel_cons, execStepsFuel_cons]
    have hs := stepF_rel fuel ihf fs s h step
    revert hs
    cases stepF fuel fs step <;> cases stepV fuel s step <;> intro hs <;>
      simp only [OptRel] at hs ⊢
    exact ih _ _ hs

/-! ### Entry points -/

theorem fromConstrs_stateRel (constrs : Array Constr) (numVars : Nat) (objective : Objective)
    (offset : Int) :
    StateRel (FBoolCheckState.fromConstrs constrs numVars objective offset)
      (BoolCheckState.fromConstrs constrs numVars objective offset) :=
  { db := (fromConstrs_rel constrs numVars objective offset).1
    inv := (fromConstrs_rel constrs numVars objective offset).2
    idx := IndexRefine.IdxInv.fromConstrs constrs numVars objective offset
    core := fun _ => rfl
    origConstrs := rfl, objective := rfl, offset := rfl, curObj := rfl, curOffset := rfl,
    best := rfl, bestWit := rfl, chk := rfl, hasObj := rfl, coreOnly := rfl, nextId := rfl,
    numVars := rfl, formulaSize := rfl, s2c := rfl, orders := rfl, ord := rfl }

theorem conclCtx_eq {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s) :
    fs.conclCtx = s.conclCtx := by
  simp only [FBoolCheckState.conclCtx, BoolCheckState.conclCtx, h.objective, h.offset,
    h.curObj, h.curOffset, h.best, h.bestWit, h.chk]

theorem lookup_eq {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s) :
    (fun (id : Nat) => (fs.db[id]?).map fromFConstr) = (fun (id : Nat) => s.db[id]?) :=
  funext fun id => h.db id

/-- The contradiction test on a database entry, under `DBRel`. -/
theorem contra_lookup_eq' {fdb : Std.HashMap Nat FConstr} {db : Std.HashMap Nat Constr}
    (hrel : DBRel fdb db) (id : Nat) :
    (match fdb[id]? with | some c => c.isContra | none => false) =
      (match db[id]? with | some c => c.isContra | none => false) := by
  have := hrel id
  cases hf : fdb[id]? <;> cases hv : db[id]? <;> rw [hf, hv] at this <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this <;>
    simp only
  subst this; exact isContra_eq _

theorem contra_lookup_eq {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (id : Nat) :
    (match fs.db[id]? with | some c => c.isContra | none => false) =
      (match s.db[id]? with | some c => c.isContra | none => false) :=
  contra_lookup_eq' h.db id

theorem hasFUnsatConclusion_eq {fs : FBoolCheckState} {s : BoolCheckState} (h : StateRel fs s)
    (steps : Array PBCatcher.ProofStep) :
    hasFUnsatConclusion steps fs = hasUnsatConclusion steps s := by
  unfold hasFUnsatConclusion hasUnsatConclusion
  rw [h.best, conclCtx_eq h]
  cases lastFooter steps with
  | none => rfl
  | some p =>
    rcases p with ⟨o, st⟩
    cases st <;> try rfl
    rename_i id
    have := h.db id
    cases hf : fs.db[id]? <;> cases hv : s.db[id]? <;> rw [hf, hv] at this <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this <;>
      simp only [hf, hv]
    subst this; rw [isContra_eq]

/-- **`checkProofBoolFast` equals `checkProofBool`** on every input. -/
theorem checkProofBoolFast_eq (constrs : Array Constr) (numVars : Nat) (objective : Objective)
    (names : List (String × Nat)) (proofStr : String) :
    checkProofBoolFast constrs numVars objective names proofStr =
      checkProofBool constrs numVars objective names proofStr := by
  unfold checkProofBoolFast checkProofBool
  cases PBCatcher.parseVeriPBProofWith (PBCatcher.VarTable.ofList names numVars) proofStr with
  | error _ => rfl
  | ok pd =>
    simp only
    have hr := execStepsFuel_rel (pbcDepth pd.steps.toList + 1)
      _ _ pd.steps.toList (fromConstrs_stateRel constrs (max numVars pd.numVars) objective 0)
    revert hr
    cases execFStepsFuel (pbcDepth pd.steps.toList + 1)
        (FBoolCheckState.fromConstrs constrs (max numVars pd.numVars) objective 0) pd.steps.toList <;>
      cases execStepsFuel (pbcDepth pd.steps.toList + 1)
        (BoolCheckState.fromConstrs constrs (max numVars pd.numVars) objective 0) pd.steps.toList <;>
      intro hr <;> simp only [OptRel] at hr
    all_goals first | rfl | exact hasFUnsatConclusion_eq hr _

/-- **`proofClaimFast?` equals `proofClaim?`** on every input. -/
theorem proofClaimFast?_eq (constrs : Array Constr) (numVars : Nat) (objective : Objective)
    (offset : Int) (names : List (String × Nat)) (proofStr : String) :
    proofClaimFast? constrs numVars objective offset names proofStr =
      proofClaim? constrs numVars objective offset names proofStr := by
  unfold proofClaimFast? proofClaim?
  cases PBCatcher.parseVeriPBProofWith (PBCatcher.VarTable.ofList names numVars) proofStr with
  | error _ => rfl
  | ok pd =>
    simp only
    have hr := execStepsFuel_rel (pbcDepth pd.steps.toList + 1)
      _ _ pd.steps.toList (fromConstrs_stateRel constrs (max numVars pd.numVars) objective offset)
    revert hr
    cases execFStepsFuel (pbcDepth pd.steps.toList + 1)
        (FBoolCheckState.fromConstrs constrs (max numVars pd.numVars) objective offset)
        pd.steps.toList <;>
      cases execStepsFuel (pbcDepth pd.steps.toList + 1)
        (BoolCheckState.fromConstrs constrs (max numVars pd.numVars) objective offset)
        pd.steps.toList <;>
      intro hr <;> simp only [OptRel] at hr
    · rfl
    · simp only
      rw [conclCtx_eq hr, lookup_eq hr]
      rcases lastFooter pd.steps with _ | ⟨o, st⟩ <;> rfl

/-- **`checkProofClaimBoolFast` equals `checkProofClaimBool`** on every input. -/
theorem checkProofClaimBoolFast_eq (constrs : Array Constr) (numVars : Nat)
    (objective : Objective) (offset : Int) (names : List (String × Nat))
    (proofStr : String) (claim : Claim) :
    checkProofClaimBoolFast constrs numVars objective offset names proofStr claim =
      checkProofClaimBool constrs numVars objective offset names proofStr claim := by
  unfold checkProofClaimBoolFast checkProofClaimBool
  rw [proofClaimFast?_eq]

end PBCatcher.Reflect.Fast.StepRefine
