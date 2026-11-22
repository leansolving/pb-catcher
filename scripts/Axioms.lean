/-
Axiom audit for the whole project.

Run after `lake build`:

    lake env lean scripts/Axioms.lean

Every theorem of the project may depend only on `propext`, `Classical.choice`,
`Quot.sound` and the per-use `_native.*.ax_N` axioms that `Lean.Meta.nativeEqTrue`
introduces for native evaluation. Anything else (in particular `sorryAx`)
fails the run with a nonzero exit code.

The refinement theorems in `strict` (the fast path equals the verified
checker, the soundness corollaries of the fast checker, and the `@[csimp]`
rule `NormRefine.normalizeConstr_eq_fast` that the compiler applies to the
checker code) must not use
native evaluation either: they may depend only on `propext`,
`Classical.choice` and `Quot.sound`. Every `@[csimp]` theorem of the project
must be in `strict`, so a compiler replacement rule cannot rest on native
evaluation.

Every native axiom is classified by `PBCatcher.AxiomAudit.classifyNative`
(`scripts/AxiomAudit.lean`): its type must be syntactically `@Eq Bool e true`,
and either `e` is an application of the fast checker
(`Fast.checkProofBoolFast` or `Fast.checkProofClaimBoolFast`), or `e` is a
`Decidable.decide` term (`native_decide`) that does not reach any checker
entry point or step loop through definition bodies (the witness and
exhaustive-search checks of the applications). Any other native axiom fails
the run. `scripts/AxiomsNeg.lean` checks that the classifier rejects
forged and wrapped native axioms.
-/
import PBCatcher
import AxiomAudit

open Lean PBCatcher.AxiomAudit

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Theorems checked against `allowed` alone, without native-evaluation axioms. -/
def strict : List Name :=
  [``PBCatcher.Reflect.Fast.StepRefine.checkProofBoolFast_eq,
   ``PBCatcher.Reflect.Fast.StepRefine.proofClaimFast?_eq,
   ``PBCatcher.Reflect.Fast.StepRefine.checkProofClaimBoolFast_eq,
   ``PBCatcher.Reflect.Fast.StepRefine.checkProofBoolFast_sound,
   ``PBCatcher.Reflect.Fast.StepRefine.checkProofClaimBoolFast_sound,
   ``PBCatcher.NormRefine.normalizeConstrFast_eq,
   ``PBCatcher.NormRefine.normalizeConstr_eq_fast]

def isAllowed (ax : Name) : Bool :=
  allowed.contains ax || isNative ax

def isProjectModule (m : Name) : Bool :=
  m.getRoot == `PBCatcher || m == `PBCatcherKernel

run_cmd do
  let env ← getEnv
  let missing := missingNames env
  unless missing.isEmpty do
    throwError m!"audit constants missing from the environment: {missing}"
  let mut theorems := 0
  let mut native := 0
  let mut bad : Array (Name × Name) := #[]
  let mut nativeAxs : NameSet := {}
  let mut csimpThms : Array Name := #[]
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    unless isProjectModule modName do continue
    for c in modData.constNames do
      match env.find? c with
      | some (.thmInfo _) =>
        theorems := theorems + 1
        if Compiler.hasCSimpAttribute env c then csimpThms := csimpThms.push c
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
  let csimpUnlisted := csimpThms.filter (!strict.contains ·)
  logInfo m!"csimp audit: {csimpThms.size} project @[csimp] theorems, {csimpUnlisted.size} not in the strict list"
  let mut fastAx := 0
  let mut decideAx := 0
  let mut rejected : Array (Name × String) := #[]
  for ax in nativeAxs.toList do
    let some (.axiomInfo info) := env.find? ax
      | throwError m!"native axiom {ax} not found in the environment"
    match classifyNative env info.type with
    | .ok .fast => fastAx := fastAx + 1
    | .ok .decide => decideAx := decideAx + 1
    | .error reason => rejected := rejected.push (ax, reason)
  logInfo m!"native axiom audit: {nativeAxs.size} distinct native axioms, {fastAx} about the fast checker, {decideAx} native_decide checks that do not reach the checker, {rejected.size} rejected"
  unless bad.isEmpty do
    throwError m!"disallowed axioms: {bad.toList}"
  unless strictBad.isEmpty do
    throwError m!"disallowed axioms in refinement theorems: {strictBad.toList}"
  unless csimpUnlisted.isEmpty do
    throwError m!"@[csimp] theorems missing from the strict list: {csimpUnlisted.toList}"
  if csimpThms.isEmpty then
    throwError "no project @[csimp] theorem found (expected NormRefine.normalizeConstr_eq_fast)"
  unless rejected.isEmpty do
    throwError m!"rejected native axioms: {rejected.toList}"
  if fastAx == 0 then
    throwError "no native axiom about the fast checker found (audit sees no data)"
