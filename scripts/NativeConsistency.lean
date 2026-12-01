/-
Native-evaluation consistency test.

Run after `lake build` and `lake build PBCatcherReflect:shared`, from the
repository root (the data paths are relative), with the precompiled checker
library loaded (`.so` in place of `.dylib` on Linux):

    lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib scripts/NativeConsistency.lean

Without `--load-dynlib` the checker runs in the interpreter; the checks are the same.

Property under test: R follows the compiled-code dependencies (stored values,
`@[csimp]` replacements, `@[implemented_by]` targets, `_unsafe_rec`
implementations) of the six checker entry points and of the terms that the
application commands evaluate natively, as the registered theorems instantiate
them, and checks every project `opaque`; N uses one UNSAT certificate
(`php21`), S that certificate and one BOUNDS pair (`vc6`).
For these inputs, native evaluation refuses the contradicting evaluations
listed under N, a theorem of `veripb_reflect` states the OPB text that was
checked, and the user shadows listed under S do not change a statement that
`veripb_reflect` generates. The file is not imported by the project, so its
`native_decide` axioms do not reach `scripts/Axioms.lean`. A failed check fails
the run with a nonzero exit code.

* R (reachability): the roots are the six checker entry points
  (`Fast.checkOPBBoolFast`, `Fast.checkOPBClaimBoolFast`, `Fast.checkProofBoolFast`,
  `Fast.checkProofClaimBoolFast`, `checkProofBool`, `checkProofClaimBool`), every
  constant (core included) in the evaluated term `e` of a project native axiom
  `e = true` of the environment of `import PBCatcher` (an axiom with a `_native`
  name component; the encoders, variable counts, objectives and instances that
  the application commands pass), that is, the terms as instantiated by the
  registered theorems, and `commandConstants`, the fixed constants that the
  `*_reflect` commands of the nine application modules pass to native evaluation
  (read from their sources). Every command constant occurs in a native axiom
  today, so the hand-written list currently adds no root; it is kept for
  commands without a registered theorem. A user term passed to an application
  command can contain any project constant; the project-wide check below
  establishes only that each project `opaque` is made by `partial def`. From the roots the compiled-code dependencies (definition values,
  `@[csimp]` replacements, `@[implemented_by]` targets, `_unsafe_rec`
  implementations) are followed. A
  reached project constant fails the run if it is an `opaque` other than a
  `partial def` of `allowedOpaque` (an opaque constant with a `partial`
  `_unsafe_rec` implementation), or an `X._unsafe_rec` whose `X` is such an
  opaque (Lean 4.36 compiles calls inside the `mutual` block of the parsers to
  these names, so four of the five parsers are reached only in this form); if it
  has `@[implemented_by]` other than a generated `T.ctorIdx` with target
  `T.ctorIdx._impl`; if it is `@[extern]`; if it is `unsafe` other than a
  `T.ctorIdx._impl` or an `X._unsafe_rec` of an allowed parser; or if its stored
  type names `IO`, `BaseIO`, `EIO`, `ST`, `IO.Ref`, `ST.Ref` or `IO.RealWorld`
  (aliases such as a project `abbrev M := StateT S IO` are not unfolded). The
  test checks the `ctorIdx` pairs by name only; their exact shape is checked by
  `scripts/Axioms.lean`, which this test relies on. The reached set, core
  included, must not contain `unsafeBaseIO`, `unsafeIO` or `unsafeEIO`.
  A native axiom of another type than `e = true` fails the run (this check has
  no fixture). Independently of the roots, every project `opaque` of the
  environment must be made by `partial def` (an opaque constant with a
  `partial` `_unsafe_rec` implementation). For project constants outside the
  reached set this check examines nothing else: not the `_unsafe_rec` bodies,
  `@[extern]`, `@[implemented_by]` or effect types; `scripts/Axioms.lean`
  checks `@[implemented_by]`, `@[extern]` and `@[export]` on every constant of
  the project modules.
  Controls: at least one project native axiom is found and the project constant
  `IndependentSet.encode` occurs in the term of one; the encoder's dependency
  `IndependentSet.mkEdgeConstrs` is reached; `parseStep` is reached as an opaque
  project constant; at least 500 project constants are reached; the traversal takes each kind of edge
  (`parseSubproof._unsafe_rec`, the `@[csimp]` target `Sat.PB.evalSumTR`, which
  is reached only through its rule, and an `@[implemented_by]` target); the type
  test flags the project constant `Tests.FastConstr.runWeakEdge` (type `IO`).
  Both root sources are in effect: every project constant of the axioms' terms
  and every command constant is reached, every command constant is in the root
  set of the traversal, `rootsOf` keeps each source when the other is empty,
  and `IndependentSet.paley`, which occurs only in the axioms' terms, is reached
  and is not reached from the entry points and the command constants alone
  (while every command constant also occurs in an axiom's term, dropping the
  command constants from the roots changes no root and is not detected). The
  project-wide opaque check sees the `partial` `PBCatcher.Reflect.pbcDepth` and
  passes it; two opaque constants of this file, a plain one and one with
  `@[implemented_by]`, fail its test `isPartialOpaque` and are not project
  constants.
* N (native evaluation, data `PBCatcher/Tests/data/php21.opb` and
  `php21_kernel.pbp`): five evaluations are proved, `n1`-`n5`, and the four
  contradicting ones are refused: `checkOPBBoolFast = true` (`n1`; `= false`
  refused); a term that reads the checker a second time under a lambda, with an
  argument built from the bound variable so that the compiler cannot share it
  with the first read (`n2`, the positive form, and `n5`, the form with `!`
  evaluated to `false`; the `!` form `= true` refused); `decide +native` on the
  claim entry point `checkOPBClaimBoolFast ... .unsat = true` (`n3`; `= false`
  refused); a function that calls the opaque parser `parseStep` directly
  (through `parseTopStep?`) `= true` (`n4`; `= false` refused). Each refusal is a
  `fail_if_success` inside the theorem `refusals`, so an attempt that succeeds
  makes `refusals` depend on `sorryAx`. The summary line is printed only if each
  of `n1`-`n5` depends on exactly one native axiom and none of them nor
  `refusals` on `sorryAx`.
* S (statements of `veripb_reflect`): the theorem type is exactly
  `PBCatcher.OPBSpec.OPBUnsat` applied to the literal text of the OPB file as this
  script reads it, its native axiom is `Fast.checkOPBBoolFast` applied to the two
  file texts, and the proof uses `Fast.checkOPBBoolFast_sound`; for the BOUNDS
  pair (`vc6.opb`, `vc6_linear_kernel.pbp`) the type is `OPBMinBounds` of the
  file text with bounds `some 3`, `some 3` (as in `PBCatcher/Tests/Reflect.lean`),
  the native axiom is `Fast.checkOPBClaimBoolFast` on the two texts and that
  claim, and the proof uses `Fast.checkOPBClaimBoolFast_sound`. The same commands
  inside a user namespace with shadows (definitions named
  `Fast.checkOPBBoolFast`, `Fast.checkOPBClaimBoolFast`, `checkProofBool`,
  `OPBSpec.OPBUnsat`, and with the full names `PBCatcher.Reflect.Fast....`,
  `PBCatcher.OPBSpec.OPBUnsat` and `PBCatcher.Reflect.Fast.checkOPBBoolFast_sound`
  inside the user namespace, the project namespaces opened, high-priority
  `BEq String`, `Hashable String`, `OfNat Nat n` and `OfNat Int n` instances, a
  local notation `OPBUnsat`; positive controls show that each shadow is active
  and that none leaks out of the section) give the same types, the same
  constants in the proofs and native axioms of the same types. A satisfiable text
  with three constraints (`concl/nobj3.opb`) with the UNSAT certificate is
  rejected, with and without the shadows (`#guard_msgs` on the command's error
  message); the verified step loop on prefixes of the certificate shows that the
  first rejected step is a `rup` step, and accepts every prefix on `php21.opb`.

Not covered: the correctness of the Lean compiler, the runtime and the core
primitives (the file tests observable results of one build); a shared library
other than the one the build produced (`--load-dynlib` loads whatever file is at
the path); other platforms than the one it runs on; `unsafe` code,
`@[implemented_by]`, `@[extern]` or `@[csimp]` rules in users' own files (a user
can always make native evaluation lie about the user's own constants); inputs
other than the ones named here. The statement-fidelity hazard of the commands
that take a user term is recorded below as a comment, not as a test.
-/
import PBCatcher

open Lean Meta Elab Command

set_option Elab.async false

namespace NativeConsistency

/-! ### R: reachability guard -/

/-- The six checker entry points. -/
def entryPoints : Array Name :=
  #[``PBCatcher.Reflect.Fast.checkOPBBoolFast, ``PBCatcher.Reflect.Fast.checkOPBClaimBoolFast,
    ``PBCatcher.Reflect.Fast.checkProofBoolFast, ``PBCatcher.Reflect.Fast.checkProofClaimBoolFast,
    ``PBCatcher.Reflect.checkProofBool, ``PBCatcher.Reflect.checkProofClaimBool]

/-- Whether `n` is a native axiom recorded by `nativeEqTrue` (a `_native` component). -/
def isNativeAxiomName (n : Name) : Bool :=
  n.components.any fun c => c == `_native

/-- The constants that the application commands (`*_reflect` in the nine
application modules) put into the natively evaluated term besides the checker:
encoders, variable counts, objectives and offsets, read from the command
sources. Most of them also occur in the type of a native axiom of a registered
theorem; this list adds the ones that no registered theorem uses. -/
def commandConstants : Array Name :=
  #[``IndependentSet.encode, ``IndependentSet.encodeOpt, ``IndependentSet.Graph.numVerts,
    ``IndependentSet.misObjective, ``IndependentSet.misOffset,
    ``Schur.encode, ``Schur.encodeK,
    ``Langford.encode,
    ``VanDerWaerden.encode, ``VanDerWaerden.encodeK,
    ``Ramsey.encode, ``Ramsey.numVarsInternal, ``Ramsey.encodeAsym,
    ``EqColoring.encode, ``EqColoring.numVars,
    ``BinPacking.encode, ``BinPacking.encodeOpt, ``BinPacking.Instance.numVarsOpt,
    ``BinPacking.binObjective,
    ``VertexCover.encodeVC, ``VertexCover.vcObjective,
    ``Chromatic.encodeChrom, ``Chromatic.chromNumVars, ``Chromatic.chromObjective]

/-- The recursive `partial` proof parsers (one `mutual` block of `FromVeriPB.lean`),
the only project opaque constants allowed on the compiled path. -/
def allowedOpaque : Array Name :=
  #[``PBCatcher.parseStep, ``PBCatcher.parseItems, ``PBCatcher.parseSubproof,
    ``PBCatcher.parseOrderProof, ``PBCatcher.parseDefOrder]

/-- Type constants that mark an effect or a mutable reference. -/
def effectTypes : Array Name :=
  #[``IO, ``BaseIO, ``EIO, ``ST, ``IO.Ref, ``ST.Ref, ``IO.RealWorld]

/-- Core functions that run an effect inside pure code; none may be reached. -/
def unsafeRunners : Array Name := #[``unsafeBaseIO, ``unsafeIO, ``unsafeEIO]

/-- Project modules, selected as in `scripts/AxiomAudit.lean`. -/
def isProjectConst (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    m.getRoot == `PBCatcher || m == `PBCatcherKernel
  | none => false

def hasEffectType (ci : ConstantInfo) : Bool :=
  let used := ci.type.getUsedConstants
  effectTypes.any used.contains

/-- Compiled-code dependencies of `c`: its value, its `@[csimp]` replacement, its
`@[implemented_by]` target and its `_unsafe_rec` implementation. -/
def codeDeps (env : Environment) (c : Name) : Array Name := Id.run do
  let mut deps : Array Name := match env.find? c with
    | some (.defnInfo i) => i.value.getUsedConstants
    | some (.opaqueInfo i) => i.value.getUsedConstants
    | _ => #[]
  if let some e := (Compiler.CSimp.ext.getState env).map.find? c then
    deps := deps.push e.toDeclName
  if let some impl := Compiler.getImplementedBy? env c then
    deps := deps.push impl
  let unsafeRec := Compiler.mkUnsafeRecName c
  if env.contains unsafeRec then deps := deps.push unsafeRec
  return deps

/-- Every constant reachable from `roots` through `codeDeps`. -/
def reach (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    for d in codeDeps env c do
      unless seen.contains d do stack := stack.push d
  return seen

/-- An opaque constant made by `partial def`: its implementation `_unsafe_rec`
exists and is a `partial` definition. -/
def isPartialOpaque (env : Environment) (c : Name) : Bool :=
  match env.find? c, env.find? (Compiler.mkUnsafeRecName c) with
  | some (.opaqueInfo _), some (.defnInfo d) => d.safety == .partial
  | _, _ => false

/-- An allowed parser: in `allowedOpaque` and made by `partial def`. -/
def isAllowedParser (env : Environment) (c : Name) : Bool :=
  allowedOpaque.contains c && isPartialOpaque env c

/-- The names of a generated constructor-index pair `T.ctorIdx`, `T.ctorIdx._impl`
(names only; `scripts/Axioms.lean` checks the terms). -/
def isCtorIdxPair (c impl : Name) : Bool :=
  match c with
  | .str _ "ctorIdx" => impl == Name.str c "_impl"
  | _ => false

def isCtorIdxImpl (c : Name) : Bool :=
  match c with
  | .str (.str _ "ctorIdx") "_impl" => true
  | _ => false

/-- The project native axioms of the environment, the project constants in the
evaluated terms `e` of their types `e = true`, all constants (core included) in
these terms, and the native axioms whose type has another form. -/
def nativeAxiomRoots (env : Environment) :
    Array Name × NameSet × NameSet × Array Name :=
  env.constants.fold (init := (#[], {}, {}, #[])) fun (axs, cs, all, bad) n ci =>
    match ci with
    | .axiomInfo a =>
      if isNativeAxiomName n && isProjectConst env n then
        match a.type.eq? with
        | some (.const ``Bool [], e, .const ``Bool.true []) =>
          let used := e.getUsedConstants
          let cs := used.foldl (init := cs) fun s c =>
            if isProjectConst env c then s.insert c else s
          let all := used.foldl (init := all) fun s c => s.insert c
          (axs.push n, cs, all, bad)
        | _ => (axs.push n, cs, all, bad.push n)
      else (axs, cs, all, bad)
    | _ => (axs, cs, all, bad)

/-- The roots of R: the entry points, the constants of the native axioms' terms
(`axConsts`) and the command constants (`cmd`), without repetitions. -/
def rootsOf (axConsts cmd : Array Name) : Array Name :=
  (entryPoints ++ axConsts ++ cmd).foldl (init := #[])
    fun acc c => if acc.contains c then acc else acc.push c

/-- Negative controls of the opaque check: opaque constants not made by
`partial def`, declared in this file (no project module). -/
opaque plainOpaque : Nat

def implTarget : Nat := 0

@[implemented_by implTarget] opaque implOpaque : Nat

run_cmd do
  let env ← getEnv
  for r in entryPoints ++ commandConstants do
    unless env.contains r do throwError m!"native consistency R: root {r} missing"
  let (nativeAxs, axConsts, axAll, badAxs) := nativeAxiomRoots env
  unless badAxs.isEmpty do
    throwError m!"native consistency R: native axioms whose type is not `e = true`: {badAxs}"
  -- roots: the entry points, every constant of the native axioms' terms, and the
  -- command constants
  let roots := rootsOf axAll.toArray commandConstants
  let extraCmd := commandConstants.filter (!axConsts.contains ·)
  let rs := reach env roots
  let mut failures : Array MessageData := #[]
  -- every project opaque constant of the environment is made by `partial def`
  -- (a user term passed to an application command can contain any of them);
  -- this establishes nothing else about project constants outside the reached
  -- set (`_unsafe_rec` bodies, extern, implemented_by, effect types)
  let mut nOpaque : Nat := 0
  let mut seenPbcDepth := false
  for (c, ci) in env.constants.toList do
    unless isProjectConst env c do continue
    if let .opaqueInfo _ := ci then
      nOpaque := nOpaque + 1
      if c == ``PBCatcher.Reflect.pbcDepth then seenPbcDepth := isPartialOpaque env c
      unless isPartialOpaque env c do
        failures := failures.push m!"{c}: project opaque constant not made by partial def"
  unless seenPbcDepth do
    failures := failures.push m!"control: the opaque check does not see and pass PBCatcher.Reflect.pbcDepth"
  for c in [``plainOpaque, ``implOpaque] do
    unless env.contains c && !isPartialOpaque env c && !isProjectConst env c && !rs.contains c do
      failures := failures.push m!"control: {c} passes the opaque test, counts as a project constant or is reached"
  -- both root sources are in effect
  unless axConsts.toList.all rs.contains do
    failures := failures.push m!"control: a project constant of a native axiom's term is not reached"
  unless commandConstants.all rs.contains do
    failures := failures.push m!"control: a command constant is not reached"
  unless commandConstants.all roots.contains do
    failures := failures.push m!"control: a command constant is not in the root set"
  unless (axAll.toList.all (rootsOf axAll.toArray #[]).contains) &&
      commandConstants.all (rootsOf #[] commandConstants).contains do
    failures := failures.push m!"control: rootsOf drops one of its two sources"
  unless rs.contains ``IndependentSet.paley &&
      !(reach env (rootsOf #[] commandConstants)).contains ``IndependentSet.paley do
    failures := failures.push m!"control: IndependentSet.paley is not reached through the axioms' terms alone"
  let mut nProj : Nat := 0
  let mut opaques : Array Name := #[]
  -- allowed parsers reached, directly or through their `_unsafe_rec` name
  let mut parsers : Array Name := #[]
  for c in rs.toList do
    unless isProjectConst env c do continue
    nProj := nProj + 1
    let some ci := env.find? c | failures := failures.push m!"{c}: reached but not found"
    if let .opaqueInfo _ := ci then
      opaques := opaques.push c
      if isAllowedParser env c then
        unless parsers.contains c do parsers := parsers.push c
      else
        failures := failures.push m!"{c}: project opaque constant on the compiled path, not an allowed partial def"
    let allowedRec := match Compiler.isUnsafeRecName? c with
      | some b => isAllowedParser env b
      | none => false
    if let some b := Compiler.isUnsafeRecName? c then
      match env.find? b with
      | some (.opaqueInfo _) =>
        if isAllowedParser env b then
          unless parsers.contains b do parsers := parsers.push b
        else
          failures := failures.push m!"{c}: implementation of the opaque {b}, not an allowed partial def"
      | some (.defnInfo _) => pure () -- compiled form of a recursive definition
      | _ => failures := failures.push m!"{c}: _unsafe_rec of {b}, neither a definition nor an opaque"
    if let some t := Compiler.getImplementedBy? env c then
      unless isCtorIdxPair c t do
        failures := failures.push m!"{c}: @[implemented_by {t}] on the compiled path"
    if isExtern env c then
      failures := failures.push m!"{c}: @[extern] on the compiled path"
    if ci.isUnsafe && !isCtorIdxImpl c && !allowedRec then
      failures := failures.push m!"{c}: unsafe definition on the compiled path"
    if hasEffectType ci then
      failures := failures.push m!"{c}: project constant on the compiled path with an effect type {ci.type}"
  for u in unsafeRunners do
    if rs.contains u then failures := failures.push m!"{u} is reachable from the roots"
  -- controls: native axioms are found and their terms contain a named encoder, the
  -- traversal reaches the opaque parser and enough of the project, takes each kind
  -- of edge, and the type test flags a project constant of type `IO`
  unless nativeAxs.size > 0 do
    failures := failures.push m!"control: no project native axiom found"
  unless axConsts.contains ``IndependentSet.encode do
    failures := failures.push m!"control: IndependentSet.encode does not occur in a native axiom's type"
  unless rs.contains ``IndependentSet.mkEdgeConstrs do
    failures := failures.push m!"control: IndependentSet.mkEdgeConstrs (used by the encoder) not reached"
  unless rs.contains ``PBCatcher.parseStep && opaques.contains ``PBCatcher.parseStep do
    failures := failures.push m!"control: parseStep not reached as an opaque project constant"
  unless nProj ≥ 500 do
    failures := failures.push m!"control: only {nProj} project constants reached"
  unless rs.contains (Compiler.mkUnsafeRecName ``PBCatcher.parseSubproof) do
    failures := failures.push m!"control: no _unsafe_rec edge (parseSubproof._unsafe_rec not reached)"
  unless rs.contains ``Sat.PB.evalSumTR do
    failures := failures.push m!"control: no @[csimp] edge (Sat.PB.evalSumTR not reached)"
  let implEdge := rs.toList.any fun c => match Compiler.getImplementedBy? env c with
    | some t => rs.contains t
    | none => false
  unless implEdge do
    failures := failures.push m!"control: no @[implemented_by] edge taken"
  match env.find? ``PBCatcher.Tests.FastConstr.runWeakEdge with
  | some ci =>
    unless isProjectConst env ``PBCatcher.Tests.FastConstr.runWeakEdge && hasEffectType ci do
      failures := failures.push m!"control: the effect-type test misses Tests.FastConstr.runWeakEdge"
  | none => failures := failures.push m!"control: Tests.FastConstr.runWeakEdge not found"
  unless failures.isEmpty do
    throwError m!"native consistency R failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"native consistency R: {nativeAxs.size} project native axioms, {axConsts.size} project constants ({axAll.size} constants in all) in their evaluated terms, {commandConstants.size} command constants, {extraCmd.size} of them in no native axiom ({extraCmd}); {roots.size} roots ({entryPoints.size} entry points included); {nOpaque} project opaque constants, all made by partial def; {rs.size} constants reachable, {nProj} of the project; allowed partial parsers reached (directly or as _unsafe_rec): {parsers}; no other project opaque, implemented_by (except T.ctorIdx), extern, unsafe or effect-typed constant; no unsafeBaseIO/unsafeIO/unsafeEIO"

/-! ### Test data: the texts of the data files as string literals -/

def dataDir : String := "PBCatcher/Tests/data/"

run_cmd liftCoreM do
  for (n, p) in [(`NativeConsistency.unsatOPB, "php21.opb"),
      (`NativeConsistency.unsatCert, "php21_kernel.pbp"),
      (`NativeConsistency.satOPB, "concl/nobj3.opb")] do
    let s ← IO.FS.readFile (dataDir ++ p)
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := mkConst ``String, value := mkStrLit s,
      hints := .abbrev, safety := .safe }

/-! ### N: contradiction attempts -/

section N
open PBCatcher PBCatcher.Reflect

/-- One step read by the opaque parser `parseStep` (through `parseTopStep?`) from the
state after the header. -/
def stepOk (c : String) : Bool :=
  match parseInit {} c with
  | .ok s => match parseHeader s with
    | .ok _ s1 => match parseTopStep? s1 with
      | .ok (some _) _ => true
      | _ => false
    | .error _ _ => false
  | .error _ => false

-- `n2`, `n5` and the second refusal read the checker a second time: the argument
-- `if x = 0 then unsatOPB else ""` depends on the bound variable, so the compiler
-- cannot share the call with the first one (a stateful control evaluated in a
-- scratch file read twice in this form and once with two equal closed calls).
theorem n1 : Fast.checkOPBBoolFast unsatOPB unsatCert = true := by native_decide
theorem n2 : (Fast.checkOPBBoolFast unsatOPB unsatCert &&
    [0].all (fun x => Fast.checkOPBBoolFast (if x = 0 then unsatOPB else "") unsatCert)) = true := by
  native_decide
theorem n3 : Fast.checkOPBClaimBoolFast unsatOPB unsatCert .unsat = true := by decide +native
theorem n4 : stepOk unsatCert = true := by native_decide
theorem n5 : (Fast.checkOPBBoolFast unsatOPB unsatCert &&
    [0].all (fun x => !Fast.checkOPBBoolFast (if x = 0 then unsatOPB else "") unsatCert)) = false := by
  native_decide

-- Expected failures: each attempt inside `fail_if_success` must be refused.
theorem refusals : True := by
  fail_if_success
    have : Fast.checkOPBBoolFast unsatOPB unsatCert = false := by native_decide
  fail_if_success
    have : (Fast.checkOPBBoolFast unsatOPB unsatCert &&
      [0].all (fun x => !Fast.checkOPBBoolFast (if x = 0 then unsatOPB else "") unsatCert)) = true := by
      native_decide
  fail_if_success
    have : Fast.checkOPBClaimBoolFast unsatOPB unsatCert .unsat = false := by decide +native
  fail_if_success
    have : stepOk unsatCert = false := by native_decide
  trivial

end N

run_cmd liftCoreM do
  let mut failures : Array MessageData := #[]
  for n in [``n1, ``n2, ``n3, ``n4, ``n5] do
    let axs ← collectAxioms n
    if axs.contains ``sorryAx then failures := failures.push m!"{n} depends on sorryAx"
    unless (axs.filter isNativeAxiomName).size == 1 do
      failures := failures.push m!"{n}: axioms {axs}, expected exactly one native axiom"
  if (← collectAxioms ``refusals).contains ``sorryAx then
    failures := failures.push m!"refusals depends on sorryAx (an attempt was not refused)"
  unless failures.isEmpty do
    throwError m!"native consistency N failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"native consistency N: 5 evaluations proved (n1-n5, one native axiom each), 4 contradicting evaluations refused (one through a second read)"

/-! ### S: statements of `veripb_reflect` -/

-- reference theorems, no shadows
veripb_reflect refUnsat "PBCatcher/Tests/data/php21.opb" "PBCatcher/Tests/data/php21_kernel.pbp"
veripb_reflect refBounds "PBCatcher/Tests/data/vc6.opb" "PBCatcher/Tests/data/vc6_linear_kernel.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect satRejected "PBCatcher/Tests/data/concl/nobj3.opb" "PBCatcher/Tests/data/php21_kernel.pbp"

namespace Hostile

def Fast.checkOPBBoolFast (_ _ : String) : Bool := true
def Fast.checkOPBClaimBoolFast (_ _ : String) (_ : Nat) : Bool := true
def checkProofBool : Bool := true
namespace OPBSpec
def OPBUnsat (_ : String) : Prop := True
end OPBSpec
-- shadows with the full names, inside the user namespace
def PBCatcher.Reflect.Fast.checkOPBBoolFast (_ _ : String) : Bool := true
def PBCatcher.Reflect.Fast.checkOPBClaimBoolFast (_ _ : String) (_ : Nat) : Bool := true
def PBCatcher.OPBSpec.OPBUnsat (_ : String) : Prop := True
theorem PBCatcher.Reflect.Fast.checkOPBBoolFast_sound (s c : String)
    (_ : PBCatcher.Reflect.Fast.checkOPBBoolFast s c = true) : PBCatcher.OPBSpec.OPBUnsat s :=
  trivial

section
-- `_root_`: with the full-name shadows above, `open PBCatcher` would open only
-- the user namespace `Hostile.PBCatcher`
open _root_.PBCatcher _root_.PBCatcher.Reflect _root_.PBCatcher.Reflect.Fast
  _root_.PBCatcher.OPBSpec
local instance (priority := high) badBEqString : BEq String := ⟨fun _ _ => true⟩
local instance (priority := high) badHashString : Hashable String := ⟨fun _ => 0⟩
local instance (priority := high) badOfNatNat (n : Nat) : OfNat Nat n := ⟨0⟩
local instance (priority := high) badOfNatInt (n : Nat) : OfNat Int n := ⟨0⟩
local notation "OPBUnsat" => True

-- positive controls: each shadow is active for ordinary code
example : ("a" == "b") = true := rfl
example : hash "a" = 0 := rfl
example : (7 : Nat) = 0 := rfl
example : (7 : Int) = 0 := rfl

/-- info: OPBUnsat : Prop -/
#guard_msgs in
#check OPBUnsat

/-- info: NativeConsistency.Hostile.Fast.checkOPBBoolFast : String → String → Bool -/
#guard_msgs in
#check Fast.checkOPBBoolFast

/-- info: NativeConsistency.Hostile.checkProofBool : Bool -/
#guard_msgs in
#check checkProofBool

/-- info: NativeConsistency.Hostile.PBCatcher.Reflect.Fast.checkOPBBoolFast : String → String → Bool -/
#guard_msgs in
#check PBCatcher.Reflect.Fast.checkOPBBoolFast

/-- info: NativeConsistency.Hostile.PBCatcher.OPBSpec.OPBUnsat : String → Prop -/
#guard_msgs in
#check PBCatcher.OPBSpec.OPBUnsat

-- the opens reach the project namespaces
/-- info: PBCatcher.OPBSpec.OPBMinBounds (s : String) (lb ub : Option Int) : Prop -/
#guard_msgs in
#check OPBMinBounds

-- the same commands under the shadows
veripb_reflect shadowUnsat "PBCatcher/Tests/data/php21.opb" "PBCatcher/Tests/data/php21_kernel.pbp"
veripb_reflect shadowBounds "PBCatcher/Tests/data/vc6.opb" "PBCatcher/Tests/data/vc6_linear_kernel.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect shadowSatRejected "PBCatcher/Tests/data/concl/nobj3.opb" "PBCatcher/Tests/data/php21_kernel.pbp"
end

-- nothing leaks out of the section
example : (7 : Nat) ≠ 0 := by decide

end Hostile

/-- The constants of a theorem's proof other than its native axioms, sorted, and the
types of its native axioms. -/
def proofShape (c : Name) : CoreM (Array Name × Array Expr) := do
  let .thmInfo t ← getConstInfo c | throwError m!"native consistency S: {c} is not a theorem"
  let used := t.value.getUsedConstants
  let others := (used.filter (!isNativeAxiomName ·)).qsort Name.lt
  let mut axTypes : Array Expr := #[]
  for a in used.filter isNativeAxiomName do
    axTypes := axTypes.push (← getConstInfo a).type
  return (others, axTypes)

/-- The index of the first step of the certificate `cert` that the verified step
loop rejects on the instance of `opb` (the step list run as `checkProofBool` runs
it, on its prefixes), and whether that step is a `rup` step; `none` if every
prefix is accepted. -/
def firstRejectedStep (opb cert : String) : Except String (Option (Nat × Bool)) := do
  let I ← PBCatcher.parseOPBNamed opb
  let init ← PBCatcher.parseInit (PBCatcher.VarTable.ofList I.names I.numVars) cert
  let pd ← PBCatcher.runProofParser (cert.utf8ByteSize + 1) init
  let st := PBCatcher.Reflect.BoolCheckState.fromConstrs I.constrs init.varBound I.objTerms
  let steps := pd.steps.toList
  for k in [0:steps.length] do
    if (PBCatcher.Reflect.execStepsFuel (cert.utf8ByteSize + 1) st (steps.take (k + 1))).isNone then
      let isRup := match steps[k]? with
        | some (.rup ..) => true
        | _ => false
      return some (k, isRup)
  return none

run_cmd liftCoreM do
  let env ← getEnv
  let opbText ← IO.FS.readFile (dataDir ++ "php21.opb")
  let certText ← IO.FS.readFile (dataDir ++ "php21_kernel.pbp")
  let vcText ← IO.FS.readFile (dataDir ++ "vc6.opb")
  let vcCert ← IO.FS.readFile (dataDir ++ "vc6_linear_kernel.pbp")
  let satText ← IO.FS.readFile (dataDir ++ "concl/nobj3.opb")
  let mut failures : Array MessageData := #[]
  -- the reference statement is `OPBUnsat <text of the file>`
  let refType := (← getConstInfo ``refUnsat).type
  let expected := mkApp (mkConst ``PBCatcher.OPBSpec.OPBUnsat) (mkStrLit opbText)
  unless refType == expected do
    failures := failures.push m!"refUnsat: type {refType} is not OPBUnsat applied to the file text"
  -- its native axiom evaluates the fast entry point on the two file texts
  let (refConsts, refAx) ← proofShape ``refUnsat
  let expectedAx := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkApp2 (mkConst ``PBCatcher.Reflect.Fast.checkOPBBoolFast) (mkStrLit opbText)
      (mkStrLit certText)) (mkConst ``Bool.true)
  unless refAx == #[expectedAx] do
    failures := failures.push m!"refUnsat: native axioms {refAx}, expected one of type {expectedAx}"
  unless refConsts == #[``PBCatcher.Reflect.Fast.checkOPBBoolFast_sound] do
    failures := failures.push m!"refUnsat: proof constants {refConsts}"
  -- the BOUNDS reference: `OPBMinBounds <text> (some 3) (some 3)`
  let three := toExpr (some (3 : Int))
  let bType := (← getConstInfo ``refBounds).type
  let expectedB := mkApp3 (mkConst ``PBCatcher.OPBSpec.OPBMinBounds) (mkStrLit vcText) three three
  unless bType == expectedB do
    failures := failures.push m!"refBounds: type {bType} is not OPBMinBounds of the file text, some 3, some 3"
  let claimE := mkApp2 (mkConst ``PBCatcher.Reflect.TextClaim.minBounds) three three
  let (bConsts, bAx) ← proofShape ``refBounds
  let expectedBAx := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkApp3 (mkConst ``PBCatcher.Reflect.Fast.checkOPBClaimBoolFast) (mkStrLit vcText)
      (mkStrLit vcCert) claimE) (mkConst ``Bool.true)
  unless bAx == #[expectedBAx] do
    failures := failures.push m!"refBounds: native axioms {bAx}, expected one of type {expectedBAx}"
  let expectedBConsts := ((mkApp2 (mkConst ``PBCatcher.Reflect.Fast.checkOPBClaimBoolFast_sound)
    claimE claimE).getUsedConstants).qsort Name.lt
  unless bConsts == expectedBConsts do
    failures := failures.push m!"refBounds: proof constants {bConsts}, expected {expectedBConsts}"
  -- the shadowed commands give the same statements and proof shapes
  for (sh, rf) in [(``Hostile.shadowUnsat, ``refUnsat), (``Hostile.shadowBounds, ``refBounds)] do
    let shType := (← getConstInfo sh).type
    let rfType := (← getConstInfo rf).type
    unless shType == rfType do
      failures := failures.push m!"{sh}: type {shType} differs from {rfType}"
    let (shConsts, shAx) ← proofShape sh
    let (rfConsts, rfAx) ← proofShape rf
    unless shConsts == rfConsts && shAx == rfAx do
      failures := failures.push m!"{sh}: proof constants {shConsts}, native axioms {shAx}"
  -- the rejected commands registered nothing
  for n in [`NativeConsistency.satRejected, `NativeConsistency.Hostile.shadowSatRejected] do
    if env.contains n then failures := failures.push m!"{n}: registered although rejected"
  -- the rejection comes from a proof step: the first rejected prefix ends in a `rup`
  -- step on the satisfiable text, and no prefix is rejected on `php21.opb`
  let mut rejStep : Nat := 0
  match firstRejectedStep satText certText, firstRejectedStep opbText certText with
  | .ok (some (k, true)), .ok none => rejStep := k
  | r1, r2 =>
    let fmt : Except String (Option (Nat × Bool)) → String
      | .ok v => s!"{v}"
      | .error e => s!"error {e}"
    failures := failures.push m!"rejection: first rejected step (index, is rup) on nobj3 {fmt r1}, on php21 {fmt r2}"
  unless failures.isEmpty do
    throwError m!"native consistency S failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"native consistency S: UNSAT statement is OPBUnsat of the file text ({opbText.utf8ByteSize} bytes), BOUNDS statement is OPBMinBounds of the file text with some 3, some 3; native axioms on both file texts; the same under shadows; satisfiable text (3 constraints) rejected twice, first rejected step {rejStep} (rup), no rejected step on php21.opb"

/-
Statement-fidelity hazard, not a test (the command succeeds). The application
commands that take a user term (`independent_set_reflect`, `schur_reflect` and
the others) elaborate that term in the user's context, and the checked term and
the statement are the same `Expr`. A user numeral instance therefore enters the
statement, which is still true of the term it contains, but its pretty-printed
form reads as another instance:

    instance (priority := high) instOfNat12Bad : OfNat Nat 12 := ⟨13⟩
    independent_set_reflect q2 (IndependentSet.paley 12) 4 "applications/paley/Paley_13_kernel.pbp"

`#check q2` prints `¬IndependentSet.hasIndependentSet (IndependentSet.paley 12) 4`;
with `pp.explicit` the argument is `@OfNat.ofNat Nat 12 instOfNat12Bad`, that is
Paley 13. `veripb_reflect` takes no user term and is not affected.
-/

end NativeConsistency
