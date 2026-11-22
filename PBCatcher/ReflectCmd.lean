/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.Reflect
import PBCatcher.StepRefine

/-!
# Theorem-producing commands for the reflection checker

`mkFormulaUnsatProof`, `mkClaimProof` and the `veripb_reflect` command build
proof terms of the following shape (UNSAT case; the claim case is the same
with `checkProofClaimBoolFast`, `checkProofClaimBoolFast_eq`,
`checkProofClaimBool` and `checkProofClaim_sound`):

```
checkProof_sound c n o names s
  (Eq.trans (Eq.symm (Fast.StepRefine.checkProofBoolFast_eq c n o names s)) ax)
```

where `ax : Fast.checkProofBoolFast c n o names s = true` is the per-use axiom
that `Lean.Meta.nativeEqTrue` records after evaluating the fast checker
(`ReflectFast.lean`, compiled into the precompiled library `PBCatcherReflect`)
natively. The native evaluation is about the function that is compiled and
run, under its own name; the kernel checks the equality with the verified
checker (`StepRefine.lean`) and the soundness theorem (`Reflect.lean`). No
project-level `@[implemented_by]` remains on the compiled path: the fast
checker calls `normalizeConstr`, which compiled code runs as
`normalizeConstrFast` through the `@[csimp]` rule
`NormRefine.normalizeConstr_eq_fast`, a kernel-checked theorem that the
compiler applies (it is not part of the produced proof terms, and need not
be: the evaluation axiom is about `Fast.checkProofBoolFast` as a Lean
function, and the rule only selects equal code for it).

This module is not precompiled: it imports the refinement proofs
(`PBCatcher.StepRefine`), which belong to the library `PBCatcher`, and a
precompiled module must not import a module of another library (see the
comment in `lakefile.toml`). The commands are cheap; OPB parsing and the
checker functions run in the precompiled modules. The closed term handed to
native evaluation (the constraint array literal, or an application's
`encode …` term, applied to the checker) is compiled by `nativeEqTrue`
itself as an auxiliary definition, and that definition calls the
precompiled checker.

Downstream projects that build their own `formulaUnsat` theorems import this
module (or `PBCatcher`) and call `PBCatcher.Reflect.mkFormulaUnsatProof`.
-/

namespace PBCatcher.Reflect

open Lean Lean.Meta Lean.Elab Lean.Elab.Command

/-- `h : verExpr = true` from the native axiom `ax : fastExpr = true` and
`eqThm : fastExpr = verExpr`, as `Eq.trans (Eq.symm eqThm) ax`. -/
def transferEqTrue (fastExpr verExpr eqThm ax : Expr) : Expr :=
  let boolTy := mkConst ``Bool
  mkApp6 (mkConst ``Eq.trans [Level.one]) boolTy verExpr fastExpr
    (mkConst ``Bool.true)
    (mkApp4 (mkConst ``Eq.symm [Level.one]) boolTy fastExpr verExpr eqThm) ax

/-- `mkFormulaUnsatProof`, returning `none` if the checker rejects the
proof. -/
def mkFormulaUnsatProof? (tacName : Name) (constrsExpr numVarsExpr : Expr)
    (proofStr : String) (ref? : Option Syntax) (objExpr : Expr)
    (names : List (String × Nat)) : MetaM (Option Expr) := do
  let constrsExpr ← instantiateMVars constrsExpr
  let numVarsExpr ← instantiateMVars numVarsExpr
  let objExpr ← instantiateMVars objExpr
  let namesExpr ← if names.isEmpty then pure emptyNamesExpr
    else mkNamesExpr names
  let proofStrExpr := mkStrLit proofStr
  let args := #[constrsExpr, numVarsExpr, objExpr, namesExpr, proofStrExpr]
  let fastExpr := mkAppN (mkConst ``Fast.checkProofBoolFast) args
  match ← Lean.Meta.nativeEqTrue tacName fastExpr (axiomDeclRange? := ref?) with
  | .success ax =>
    let verExpr := mkAppN (mkConst ``checkProofBool) args
    let eqThm := mkAppN (mkConst ``Fast.StepRefine.checkProofBoolFast_eq) args
    return some <| mkAppN (mkConst ``checkProof_sound)
      (args.push (transferEqTrue fastExpr verExpr eqThm ax))
  | .notTrue => return none

/-- Build a proof of `formulaUnsat constrs` from a VeriPB kernel proof.

`constrsExpr : Array Constr`, `numVarsExpr : Nat` and `objExpr : Objective`
must be closed terms (no free variables or metavariables); `objExpr`
defaults to the empty objective. `names` are the formula's variables not
written `x<N>` with their indices (`PBCatcher.OPBInstance.names`, default
`[]`). The proof text is checked by native evaluation of the fast checker
`Fast.checkProofBoolFast` through `Lean.Meta.nativeEqTrue`, which records a
per-use axiom `Fast.checkProofBoolFast constrs numVars obj names proofStr =
true` (the same mechanism as `native_decide`); the result is
`checkProof_sound constrs numVars obj names proofStr h : formulaUnsat constrs`,
where `h` rewrites the axiom with `Fast.StepRefine.checkProofBoolFast_eq`
(see the module docstring). An UNSAT conclusion is accepted only if the proof
logs no solution.

Downstream tools that produce their own `formulaUnsat` theorems (for
example from an encoding function) should call this instead of building the
bridge term by hand. `tacName` labels the axiom; `ref?` sets its declaration
range for `#print axioms`-style tooling. -/
def mkFormulaUnsatProof (tacName : Name) (constrsExpr numVarsExpr : Expr)
    (proofStr : String) (ref? : Option Syntax := none)
    (objExpr : Expr := emptyObjectiveExpr)
    (names : List (String × Nat) := []) : MetaM Expr := do
  match ← mkFormulaUnsatProof? tacName constrsExpr numVarsExpr proofStr ref?
      objExpr names with
  | some proof => return proof
  | none => throwError "VeriPB reflection checker rejected the proof"

/-- Build a proof of `claim.holds constrs obj offset` from a VeriPB kernel
proof, by native evaluation of `Fast.checkProofClaimBoolFast` (per-use axiom,
rewritten with `Fast.StepRefine.checkProofClaimBoolFast_eq` and passed to
`checkProofClaim_sound`, as in `mkFormulaUnsatProof`). The arguments must be
closed terms. -/
def mkClaimProof (tacName : Name) (constrsExpr numVarsExpr objExpr offsetExpr : Expr)
    (proofStr : String) (claim : Claim) (ref? : Option Syntax := none)
    (names : List (String × Nat) := []) : MetaM Expr := do
  let constrsExpr ← instantiateMVars constrsExpr
  let numVarsExpr ← instantiateMVars numVarsExpr
  let objExpr ← instantiateMVars objExpr
  let offsetExpr ← instantiateMVars offsetExpr
  let namesExpr ← if names.isEmpty then pure emptyNamesExpr
    else mkNamesExpr names
  let args := #[constrsExpr, numVarsExpr, objExpr, offsetExpr, namesExpr,
    mkStrLit proofStr, Reflect.mkClaimExpr claim]
  let fastExpr := mkAppN (mkConst ``Fast.checkProofClaimBoolFast) args
  match ← Lean.Meta.nativeEqTrue tacName fastExpr (axiomDeclRange? := ref?) with
  | .success ax =>
    let verExpr := mkAppN (mkConst ``checkProofClaimBool) args
    let eqThm := mkAppN (mkConst ``Fast.StepRefine.checkProofClaimBoolFast_eq) args
    return mkAppN (mkConst ``checkProofClaim_sound)
      (args.push (transferEqTrue fastExpr verExpr eqThm ax))
  | .notTrue => throwError "VeriPB reflection checker rejected the proof"

/-- `veripb_reflect name "file.opb" "proof.pbp"` checks a VeriPB kernel proof
by reflection (native evaluation of the checker, `nativeEqTrue`: one per-use
axiom `_native.veripb_reflect.ax_*`, as `native_decide`; see
`mkFormulaUnsatProof`) and registers a theorem matching the proof's conclusion (which
must close the proof: `output ... ; conclusion ... ; end pseudo-Boolean
proof ;`; an output claim `output DERIVABLE|EQUISATISFIABLE|EQUIOPTIMAL
FILE` is accepted when its bound-side preconditions hold, `outputClaimOk`,
but is not certified: the theorem is the conclusion's):
* `conclusion UNSAT : id` (no logged solution): `name : formulaUnsat F`;
* `conclusion SAT [: lits]`: `name : formulaSatisfiable F`;
* `conclusion BOUNDS lb : id ub [: lits]`:
  `name : formulaBounds F obj offset lb ub` (`INF` is `none`).
The objective in the statement is the normalized min-form `objVal obj v +
offset` (normalized nonnegative terms `obj`, constant `offset`). For
`max: f` the parser negates the objective, so the statement is about `−f`:
`lb` gives `f ≤ −lb` for every solution and `ub` gives a solution with
`f ≥ −ub`. -/
elab "veripb_reflect " n:ident
    ppSpace opbFile:str ppSpace proofFile:str : command => do
  let name := (← getCurrNamespace) ++ n.getId
  let opbPath := opbFile.getString
  let proofPath := proofFile.getString
  liftTermElabM do
    let opbStr ← IO.FS.readFile (System.FilePath.mk opbPath)
    let proofStr ← IO.FS.readFile (System.FilePath.mk proofPath)
    let inst ← match PBCatcher.parseOPBNamed opbStr with
      | .ok r => pure r
      | .error e => throwError "OPB parse error: {e}"
    let (objective, offset, fromMax) : Objective × Int × Bool :=
      match inst.objective with
      | some o => (o.terms, o.offset, o.fromMax)
      | none => ([], 0, false)
    let constrsExpr ← mkConstrArrayExpr inst.constrs
    let numVarsExpr := mkRawNatLit inst.numVars
    let objExpr ← mkObjectiveExpr objective
    let offsetExpr := toExpr offset
    let register (type value : Expr) (what : String) : TermElabM Unit := do
      -- type-check the proof term in `MetaM` first, then add it with the
      -- kernel check run synchronously (`Elab.async` off), so that
      -- "Registered" is printed only after the kernel accepted the theorem
      Meta.check value
      unless ← isDefEq (← inferType value) type do
        throwError "veripb_reflect: proof term does not have the stated type {type}"
      withOptions (Elab.async.set · false) do
        addAndCompile <| Declaration.thmDecl {
          name
          levelParams := []
          type := type
          value := value
        }
      Lean.logInfo m!"Registered {name} : {what} (checked via reflection)"
    let maxNote := (if fromMax then
      " [max: objective, bounds on its negation]" else "") ++
      Reflect.outputClaimNote proofStr
    -- UNSAT without solution logging: the fast path through
    -- `Fast.checkProofBoolFast` (`mkFormulaUnsatProof?`)
    if Reflect.lastConclusionIsUnsat proofStr then
      if let some proof ← mkFormulaUnsatProof? `veripb_reflect
          constrsExpr numVarsExpr proofStr (some (← getRef)) objExpr inst.names then
        register (mkApp (mkConst ``formulaUnsat) constrsExpr) proof
          ("formulaUnsat" ++ Reflect.outputClaimNote proofStr)
        return
      -- rejected: `proofClaimFast?` below rejects it too (`hasUnsatConclusion`
      -- and the `.unsat` claim use the same footer rule; they can only
      -- differ if the text scan and the parser disagree on the conclusion)
    match Fast.proofClaimFast? inst.constrs inst.numVars objective offset
        inst.names proofStr with
    | none => throwError "VeriPB reflection checker rejected the proof"
    | some claim =>
      let proof ← mkClaimProof `veripb_reflect constrsExpr numVarsExpr objExpr
        offsetExpr proofStr claim (ref? := some (← getRef)) (names := inst.names)
      let what := match claim with
        | .unsat => "formulaUnsat" ++ Reflect.outputClaimNote proofStr
        | .sat => "formulaSatisfiable" ++ Reflect.outputClaimNote proofStr
        | .bounds lb ub =>
          s!"formulaBounds, {Reflect.showBound lb} ≤ objective ≤ \
            {Reflect.showBound ub}{maxNote}"
      register (Reflect.claimTypeExpr constrsExpr objExpr offsetExpr claim) proof what

end PBCatcher.Reflect
