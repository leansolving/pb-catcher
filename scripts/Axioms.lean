/-
Axiom audit for the whole project.

Run after `lake build`:

    lake env lean scripts/Axioms.lean

Every theorem of the project may depend only on `propext`, `Classical.choice`,
`Quot.sound` and the per-use `_native.*.ax_N` axioms that `Lean.Meta.nativeEqTrue`
introduces for native evaluation of the checker. Anything else (in particular
`sorryAx`) fails the run with a nonzero exit code.

The refinement theorems in `strict` (the fast path equals the verified
checker) must not use native evaluation either: they may depend only on
`propext`, `Classical.choice` and `Quot.sound`.

Every native axiom whose statement mentions a checker must be about the fast
checker: its statement is `Fast.checkProofBoolFast … = true` or
`Fast.checkProofClaimBoolFast … = true`, the functions that are compiled and
run. A native axiom about the verified checker (`checkProofBool`,
`proofClaim?`, `checkProofClaimBool`) or about the checker in any other form
fails the run. Native axioms that mention no checker (the `native_decide`
witness checks of the applications) are counted separately.
-/
import PBCatcher

open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Theorems checked against `allowed` alone, without native-evaluation axioms. -/
def strict : List Name :=
  [``PBCatcher.Reflect.Fast.StepRefine.checkProofBoolFast_eq,
   ``PBCatcher.Reflect.Fast.StepRefine.proofClaimFast?_eq,
   ``PBCatcher.Reflect.Fast.StepRefine.checkProofClaimBoolFast_eq,
   ``PBCatcher.NormRefine.normalizeConstrFast_eq]

/-- The fast checker entry points that native evaluation may assert about. -/
def fastCheckers : List Name :=
  [``PBCatcher.Reflect.Fast.checkProofBoolFast,
   ``PBCatcher.Reflect.Fast.checkProofClaimBoolFast]

/-- Every checker entry point, verified or fast. -/
def checkerConsts : List Name :=
  fastCheckers ++
  [``PBCatcher.Reflect.checkProofBool, ``PBCatcher.Reflect.proofClaim?,
   ``PBCatcher.Reflect.checkProofClaimBool, ``PBCatcher.Reflect.Fast.proofClaimFast?]

/-- `some f` if `ty` is `f … = true` with `f` a constant. -/
def eqTrueHead? (ty : Expr) : Option Name :=
  match ty.eq? with
  | some (_, lhs, rhs) =>
    if rhs.isConstOf ``Bool.true then lhs.getAppFn.constName? else none
  | none => none

def mentionsChecker (ty : Expr) : Bool :=
  (ty.find? fun e => e.isConst && checkerConsts.contains e.constName!).isSome

/-- `nativeEqTrue` axioms are named `_private.<Module>.0._native.<cmd>.ax_N` or
`<thm>._native.native_decide.ax_N`. -/
def isNative (ax : Name) : Bool :=
  ax.components.contains `_native

def isAllowed (ax : Name) : Bool :=
  allowed.contains ax || isNative ax

def isProjectModule (m : Name) : Bool :=
  m.getRoot == `PBCatcher || m == `PBCatcherKernel

run_cmd do
  let env ← getEnv
  let mut theorems := 0
  let mut native := 0
  let mut bad : Array (Name × Name) := #[]
  let mut nativeAxs : NameSet := {}
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    unless isProjectModule modName do continue
    for c in modData.constNames do
      match env.find? c with
      | some (.thmInfo _) =>
        theorems := theorems + 1
        let axs ← collectAxioms c
        for ax in axs do
          if isNative ax then
            native := native + 1
            nativeAxs := nativeAxs.insert ax
          unless isAllowed ax do bad := bad.push (c, ax)
      | _ => pure ()
  logInfo m!"axiom audit: {theorems} theorems, {native} nativeEqTrue uses, {bad.size} disallowed axioms"
  let mut strictBad : Array (Name × Name) := #[]
  for c in strict do
    for ax in ← collectAxioms c do
      unless allowed.contains ax do strictBad := strictBad.push (c, ax)
  logInfo m!"refinement audit: {strict.length} theorems, {strictBad.size} axioms outside propext, Classical.choice, Quot.sound"
  let mut fastAx := 0
  let mut otherAx := 0
  let mut checkerBad : Array (Name × Expr) := #[]
  for ax in nativeAxs.toList do
    let some (.axiomInfo info) := env.find? ax
      | throwError m!"native axiom {ax} not found in the environment"
    match eqTrueHead? info.type with
    | some f =>
      if fastCheckers.contains f then fastAx := fastAx + 1
      else if mentionsChecker info.type then checkerBad := checkerBad.push (ax, info.type)
      else otherAx := otherAx + 1
    | none =>
      if mentionsChecker info.type then checkerBad := checkerBad.push (ax, info.type)
      else otherAx := otherAx + 1
  logInfo m!"native axiom audit: {nativeAxs.size} distinct native axioms, {fastAx} about the fast checker, {otherAx} without a checker, {checkerBad.size} about the checker in another form"
  unless bad.isEmpty do
    throwError m!"disallowed axioms: {bad.toList}"
  unless strictBad.isEmpty do
    throwError m!"disallowed axioms in refinement theorems: {strictBad.toList}"
  unless checkerBad.isEmpty do
    throwError m!"native axioms about the checker not in fast form: {checkerBad.toList}"
  if fastAx == 0 then
    throwError "no native axiom about the fast checker found (audit sees no data)"
