/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import Lean

/-!
# Classifier of native-evaluation axioms

Shared by the axiom audit `scripts/Axioms.lean` and its negative self-test
`scripts/AxiomsNeg.lean` (library `PBCatcherAudit`, built by `lake build`).

`Lean.Meta.nativeEqTrue` (also behind `native_decide`) records one axiom
`@Eq Bool e true` per use, named `…._native.<tactic>.ax_N`. A native axiom is
accepted only if its type is syntactically `@Eq Bool e true` and

* the head constant of `e` is the fast checker
  `PBCatcher.Reflect.Fast.checkProofBoolFast` (5 arguments) or
  `PBCatcher.Reflect.Fast.checkProofClaimBoolFast` (7 arguments): the
  evaluation of a reflection command, transferred to the verified checker by
  the proved equality in the proof term; or
* `e` is a `Decidable.decide` term (the `native_decide` form) whose
  constants do not reach a checker entry point or step loop (`checkerConsts`)
  through definition bodies: the transitive closure follows the values of
  definitions and opaque constants and `@[implemented_by]` targets, and stops
  at theorems, axioms, inductive types, constructors and recursors.

The names are written with single backticks so that this module does not
import the project; `missingNames` reports any that the environment lacks.
-/

namespace PBCatcher.AxiomAudit

open Lean

/-- The fast checker entry points with their arity. A native axiom
`f a₁ … aₙ = true` with `(f, n)` in this list is accepted. -/
def fastCheckers : List (Name × Nat) :=
  [(`PBCatcher.Reflect.Fast.checkProofBoolFast, 5),
   (`PBCatcher.Reflect.Fast.checkProofClaimBoolFast, 7)]

/-- Checker entry points and step loops, verified and fast. A `native_decide`
axiom whose term reaches one of them is rejected. -/
def checkerConsts : List Name :=
  [`PBCatcher.Reflect.checkProofBool, `PBCatcher.Reflect.proofClaim?,
   `PBCatcher.Reflect.checkProofClaimBool, `PBCatcher.Reflect.execStepsFuel,
   `PBCatcher.Reflect.Fast.execFStepsFuel, `PBCatcher.Reflect.Fast.checkProofBoolFast,
   `PBCatcher.Reflect.Fast.proofClaimFast?, `PBCatcher.Reflect.Fast.checkProofClaimBoolFast]

/-- The names of `fastCheckers` and `checkerConsts` missing from `env`
(a positive control: the audit must see the constants it looks for). -/
def missingNames (env : Environment) : List Name :=
  (fastCheckers.map (·.1) ++ checkerConsts).filter (!env.contains ·)

/-- `nativeEqTrue` axioms are named `_private.<Module>.0._native.<cmd>.ax_N`
or `<thm>._native.native_decide.ax_N`. -/
def isNative (ax : Name) : Bool :=
  ax.components.contains `_native

/-- `some e` if `ty` is syntactically `@Eq Bool e true`. -/
def eqBoolTrue? (ty : Expr) : Option Expr :=
  if ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Bool &&
      ty.appArg!.isConstOf ``Bool.true then
    some ty.appFn!.appArg!
  else none

/-- The constants whose code `c` can run: the value of a definition or opaque
constant and its `@[implemented_by]` target (which covers the `_unsafe_rec`
implementation of a `partial` function).

`@[csimp]` replacements (such as `NormRefine.normalizeConstr_eq_fast`, which
makes compiled code run `normalizeConstrFast` for `normalizeConstr`) are not
followed: a `@[csimp]` rule is a kernel-checked theorem `@f = @g`, so the
replacement computes the same function as the definition whose body is
followed here. -/
def codeDeps (env : Environment) (c : Name) : Array Name :=
  let fromValue := match env.find? c with
    | some (.defnInfo i) => i.value.getUsedConstants
    | some (.opaqueInfo i) => i.value.getUsedConstants
    | _ => #[]
  match Compiler.getImplementedBy? env c with
  | some impl => fromValue.push impl
  | none => fromValue

/-- A chain `[r, …, t]` from one of `roots` to a constant `t ∈ checkerConsts`
through `codeDeps`, if one exists. -/
def reachesChecker (env : Environment) (roots : Array Name) : Option (List Name) := Id.run do
  let mut parent : NameMap Name := {}
  let mut visited : NameSet := {}
  let mut queue : Array Name := #[]
  for r in roots do
    unless visited.contains r do
      visited := visited.insert r
      queue := queue.push r
  let mut i := 0
  while h : i < queue.size do
    let c := queue[i]
    i := i + 1
    if checkerConsts.contains c then
      let mut chain := [c]
      let mut cur := c
      while true do
        match parent.find? cur with
        | some p => chain := p :: chain; cur := p
        | none => break
      return some chain
    for d in codeDeps env c do
      unless visited.contains d do
        visited := visited.insert d
        parent := parent.insert d c
        queue := queue.push d
  return none

/-- The two accepted forms of a native axiom. -/
inductive NativeKind where
  /-- `Fast.checkProofBoolFast … = true` or `Fast.checkProofClaimBoolFast … = true`. -/
  | fast
  /-- `decide p = true` whose term does not reach the checker. -/
  | decide
  deriving BEq, Repr

/-- Classify the type of a native axiom; `.error reason` rejects it. -/
def classifyNative (env : Environment) (ty : Expr) : Except String NativeKind := do
  let some e := eqBoolTrue? ty
    | throw "type is not syntactically `@Eq Bool _ true`"
  if let some f := e.getAppFn.constName? then
    if let some (_, n) := fastCheckers.find? (·.1 == f) then
      if e.getAppNumArgs == n then return .fast
      throw s!"fast checker {f} applied to {e.getAppNumArgs} arguments, expected {n}"
  unless e.isAppOfArity ``Decidable.decide 2 do
    throw "neither the fast checker nor a `Decidable.decide` term (native_decide form)"
  if let some chain := reachesChecker env e.getUsedConstants then
    throw s!"the decided term reaches a checker constant: {" → ".intercalate (chain.map toString)}"
  return .decide

/-- The native axioms among the axioms of `c` (or `c` itself if it is a native
axiom). -/
def nativeAxiomsOf (c : Name) : CoreM (Array Name) := do
  if isNative c then
    if let some (.axiomInfo _) := (← getEnv).find? c then return #[c]
  return (← collectAxioms c).filter isNative

end PBCatcher.AxiomAudit
