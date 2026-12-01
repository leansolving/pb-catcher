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

* the head constant of `e` is a fast checker entry point
  `PBCatcher.Reflect.Fast.checkProofBoolFast` (5 arguments),
  `PBCatcher.Reflect.Fast.checkProofClaimBoolFast` (7 arguments), or one of
  the entry points on the OPB text `PBCatcher.Reflect.Fast.checkOPBBoolFast`
  (2 arguments) and `PBCatcher.Reflect.Fast.checkOPBClaimBoolFast`
  (3 arguments): the evaluation of a reflection command, transferred to the
  verified checker by the proved equality in the proof term (for the text
  entry points inside the soundness theorems `Fast.checkOPBBoolFast_sound`
  and `Fast.checkOPBClaimBoolFast_sound`); or
* `e` is a `Decidable.decide` term (the `native_decide` form) whose
  constants do not reach a checker entry point or step loop (`checkerConsts`)
  through definition bodies: the transitive closure follows the values of
  definitions and opaque constants, `@[implemented_by]` targets and the
  `f._unsafe_rec` implementation of a `partial` function `f` (which the
  compiler finds by name, `Compiler.mkUnsafeRecName`, not through
  `@[implemented_by]`), and stops at theorems, axioms, inductive types,
  constructors and recursors.

The audit rejects native axioms of the second kind as well (`tallyNative`,
`NativeTally.failures`): the project has none, and the classifier recognizes
them only so that the error message names the kind.

The module also holds the other decision functions of the audit, so that
`scripts/Axioms.lean` and the self-test call the same code:

* `projectModules`: the modules the audit scans (root `PBCatcher` or
  `PBCatcherKernel`; the scripts are not among them);
* `importOnlyDefect?`: the root module `PBCatcher` (`rootModule`), which
  `scripts/replay.sh` does not replay, must declare no constants;
* `moduleOriginDefect?`, `moduleOriginDefects`: every imported module is a
  project module or `AxiomAudit` loaded from the project's build directory, or a
  module loaded from the toolchain's `lib/lean`, and no project module imports
  `AxiomAudit`;
* `csimpCandidate`, `csimpUnlisted`: every constant (of any kind: theorem,
  axiom, definition, `unsafe` definition, `opaque`) of the form `@f = @g`
  (the only form a `@[csimp]` rule can have) and every constant
  recorded in the `csimp` extension (global, scoped, or local while active)
  must be a theorem and in `strictTheorems`, so `local` and `scoped`
  attributes, which `Compiler.hasCSimpAttribute` does not see from an
  importing module, are covered;
* `theoremDefect?`, `strictDefects`, `kindFailures`: every name of
  `strictTheorems` and every `@[csimp]` candidate must be a theorem
  (`ConstantInfo.thmInfo`); the exemption by name applies only after that;
* `reevaluates`: the evaluation that a native axiom asserts is rerun and
  must return `true`;
* `normalizerCallee?`: compiled code other than the list normalizer itself
  and the proof-side `NormRefine.R` must not call them;
* `nativeImplAttrs`, `ctorIdxPairDefect?`: no project constant may carry
  `@[implemented_by]` other than constructor-index functions `T.ctorIdx` of
  the form that Lean generates for inductive types (the audit checks each
  pair `T.ctorIdx`, `T.ctorIdx._impl` against the generator's terms), and none
  may carry `@[extern]` or `@[export]`; the attributes are tested independently;
* `unsafeRecDefect?`: a constant named `f._unsafe_rec` must be a `partial`
  definition beside an existing `f` (by name and kind);
* `moduleCSimpEntries`, `csimpEntryDefect?`: every `@[csimp]` entry that a
  project module stores must name a theorem of `strictTheorems`;
* `projectAxiomDefect?`: every project axiom must have the name form of a
  native axiom;
* `axiomsOf`, `axiomsOfInfo`, `projectCopies`, `defAxiomDefects`: the axioms of
  project constants, collected by walking their types and values (not from the
  lists stored in `.olean` files; Tarjan's algorithm, so that the members of a
  cycle get the same list), for each module's own stored copy of a constant, and
  the disallowed axioms of safe definitions and safe `opaque` constants;
* `moduleInitEntries`, `initEntryDefect?`: no project module (the root
  included) may store an `@[init]` or `@[builtin_init]` entry (both attributes,
  `.olean` and IR data).

The names are written with single backticks so that this module does not
import the project; `missingNames` reports any that the environment lacks.

The audit reads the declarations as they are stored in the `.olean` files; it
does not check that the kernel accepted them (a declaration added with
`debug.skipKernelTC` is stored like any other). `scripts/replay.sh` checks that
with `leanchecker`.
-/

namespace PBCatcher.AxiomAudit

open Lean

/-- The standard axioms that every project constant may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The fast checker entry points with their arity. A native axiom
`f a₁ … aₙ = true` with `(f, n)` in this list is accepted. -/
def fastCheckers : List (Name × Nat) :=
  [(`PBCatcher.Reflect.Fast.checkProofBoolFast, 5),
   (`PBCatcher.Reflect.Fast.checkProofClaimBoolFast, 7),
   (`PBCatcher.Reflect.Fast.checkOPBBoolFast, 2),
   (`PBCatcher.Reflect.Fast.checkOPBClaimBoolFast, 3)]

/-- Checker entry points and step loops, verified and fast. A `native_decide`
axiom whose term reaches one of them is rejected. -/
def checkerConsts : List Name :=
  [`PBCatcher.Reflect.checkProofBool, `PBCatcher.Reflect.proofClaim?,
   `PBCatcher.Reflect.checkProofClaimBool, `PBCatcher.Reflect.execStepsFuel,
   `PBCatcher.Reflect.Fast.execFStepsFuel, `PBCatcher.Reflect.Fast.checkProofBoolFast,
   `PBCatcher.Reflect.Fast.proofClaimFast?, `PBCatcher.Reflect.Fast.checkProofClaimBoolFast,
   `PBCatcher.Reflect.Fast.checkOPBBoolFast, `PBCatcher.Reflect.Fast.checkOPBClaimBoolFast]

/-- Theorems that may depend only on `propext`, `Classical.choice` and
`Quot.sound` (no native evaluation): the refinement theorems of the fast path,
the soundness corollaries of the fast checker, and the `@[csimp]` rules that
the compiler applies to the checker code: `NormRefine.normalizeConstr_eq_fast`
(array normalizer) and the stack-safe runtime forms of recursive definitions
(`Reflect.mkDBRec_eq_tr`, `Sat.PB.evalSum_eq_tr`, `Sat.PB.coeffSumR_eq_tr`,
`Sat.PB.substConstSum_eq_tr`, `Sat.PB.substRemainingTerms_eq_tr`,
`Reflect.impCostSum_eq_tr`). Every `@[csimp]` candidate of the project must
be in this list. -/
def strictTheorems : List Name :=
  [`PBCatcher.Reflect.Fast.StepRefine.checkProofBoolFast_eq,
   `PBCatcher.Reflect.Fast.StepRefine.proofClaimFast?_eq,
   `PBCatcher.Reflect.Fast.StepRefine.checkProofClaimBoolFast_eq,
   `PBCatcher.Reflect.Fast.StepRefine.checkProofBoolFast_sound,
   `PBCatcher.Reflect.Fast.StepRefine.checkProofClaimBoolFast_sound,
   -- soundness of the entry points on the OPB text (`PBCatcher/ReflectText.lean`)
   `PBCatcher.Reflect.Fast.checkOPBBoolFast_sound,
   `PBCatcher.Reflect.Fast.checkOPBClaimBoolFast_sound,
   `PBCatcher.NormRefine.normalizeConstrFast_eq,
   `PBCatcher.NormRefine.normalizeConstr_eq_fast,
   -- the OPB parser refines the specification (`PBCatcher/OPBRefine.lean`), and
   -- the normal form preserves the meaning (`PBCatcher/OPBSemantics.lean`)
   `PBCatcher.OPBRefine.parseOPBNamed_toOption,
   `PBCatcher.OPBRefine.parseOPBNamed_denotes,
   `PBCatcher.OPBRefine.parseOPBNamed_of_denotes,
   `PBCatcher.OPBRefine.parseOPBNamed_unsat,
   `PBCatcher.OPBRefine.parseOPBNamed_sat,
   `PBCatcher.OPBRefine.parseOPBNamed_minBounds,
   `PBCatcher.OPBRefine.parseOPBNamed_maxBounds,
   `PBCatcher.OPBRefine.foldlM_chk_init,
   `PBCatcher.OPBSpec.normConstraint_sat_iff,
   `PBCatcher.OPBSpec.normObjective_value,
   `PBCatcher.OPBSpec.varIndex_injOn,
   `PBCatcher.OPBSpec.OPBDenotes.unsat,
   `PBCatcher.OPBSpec.OPBDenotes.satisfiable,
   `PBCatcher.OPBSpec.OPBDenotes.minBounds,
   `PBCatcher.OPBSpec.OPBDenotes.maxBounds,
   `PBCatcher.Reflect.mkDBRec_eq_tr,
   `Sat.PB.evalSum_eq_tr,
   `Sat.PB.coeffSumR_eq_tr,
   `Sat.PB.substConstSum_eq_tr,
   `Sat.PB.substRemainingTerms_eq_tr,
   `PBCatcher.Reflect.impCostSum_eq_tr]

/-- The list normalizer and the proof-side definition that calls it. Compiled
code may call them only from themselves and from constants whose names extend
theirs by components that start with `_` (`normExempt`; a naming rule, the form
of the names the compiler gives auxiliaries, not a proof that the compiler
generated them). -/
def normalizerConsts : List Name :=
  [`PBCatcher.normalizeConstr, `PBCatcher.normalizeConstr.go, `PBCatcher.NormRefine.R]

/-- The array normalizer that the `@[csimp]` rule substitutes for
`normalizeConstr` (a positive control of the normalizer check). -/
def fastNormalizer : Name := `PBCatcher.normalizeConstrFast

/-- The names of the audit's constant lists missing from `env`
(a positive control: the audit must see the constants it looks for). -/
def missingNames (env : Environment) : List Name :=
  (fastCheckers.map (·.1) ++ checkerConsts ++ strictTheorems ++ normalizerConsts ++
    [fastNormalizer]).filter (!env.contains ·)

/-- The kind of a constant, for the audit's messages. -/
def constKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo i => if i.isUnsafe then "unsafe axiom" else "axiom"
  | .defnInfo i => match i.safety with
    | .unsafe => "unsafe def"
    | .partial => "partial def"
    | .safe => "def"
  | .opaqueInfo i => if i.isUnsafe then "unsafe opaque" else "opaque"
  | .quotInfo _ => "quotient primitive"
  | .inductInfo _ => "inductive type"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- `none` if `c` is a theorem of `env` (`ConstantInfo.thmInfo`), else its kind.
`collectAxioms` and the name lists of the audit say nothing about the kind: an
`unsafe def` (whose value may refer to itself), a definition or an `opaque`
under a listed name can have no axioms outside the allowed ones, so the two
exemptions by name, `strictTheorems` and the `@[csimp]` exemption in
`csimpUnlisted`, first require a theorem. Whether the kernel accepted the stored
theorem is not checked here: `scripts/replay.sh` replays the project modules. -/
def theoremDefect? (env : Environment) (c : Name) : Option String :=
  match env.find? c with
  | some (.thmInfo _) => none
  | some info => some (constKind info)
  | none => some "missing from the environment"

/-- The names in `names` (by default `strictTheorems`) that are not theorems of
`env`, with their kind. -/
def strictDefects (env : Environment) (names : List Name := strictTheorems) :
    Array (Name × String) :=
  names.foldl (init := #[]) fun acc c =>
    match theoremDefect? env c with
    | some k => acc.push (c, k)
    | none => acc

/-- The modules the audit scans: the project library (`PBCatcher.*`, the root
`PBCatcher` and `PBCatcherKernel`). The audit library `AxiomAudit` and the
scripts are excluded. -/
def isProjectModule (m : Name) : Bool :=
  m.getRoot == `PBCatcher || m == `PBCatcherKernel

/-- The imported project modules of `env` with their module indices. -/
def projectModules (env : Environment) : Array (Name × Nat) := Id.run do
  let mut out := #[]
  for modName in env.header.moduleNames, idx in [0:env.header.moduleNames.size] do
    if isProjectModule modName then out := out.push (modName, idx)
  return out

/-- The root module of the project. `scripts/replay.sh` does not pass it to
`leanchecker`, which reads its argument as a name prefix (the prefix `PBCatcher`
selects every `PBCatcher.*` module), so the audit requires it to declare no constants. -/
def rootModule : Name := `PBCatcher

/-- `none` if the `.olean` file `olean` of module `m` lies where the audit expects it,
else the reason: a project module or the audit library `AxiomAudit` in `projectLib`
(the project's `.lake/build/lib/lean`), any other module in `toolchainLib` (the
toolchain's `lib/lean`). The audit scans only the project modules, and
`scripts/replay.sh` replays only the project modules and `AxiomAudit`, so a module of
another library root or of a required package (the project has none) is rejected. The toolchain is recognized by the location of the
file, not by a name prefix: a package may name a module `Lean.X`. The caller passes
paths normalized by `IO.FS.realPath`. -/
def moduleOriginDefect? (m : Name) (olean projectLib toolchainLib : System.FilePath) :
    Option String :=
  let inDir (d : System.FilePath) := (d.toString ++ "/").isPrefixOf olean.toString
  if isProjectModule m || m == `AxiomAudit then
    if inDir projectLib then none
    else some s!"project module {m} is loaded from {olean}, outside {projectLib}"
  else if inDir toolchainLib then none
  else some s!"module {m} is neither a project module nor a toolchain module (loaded from {olean})"

/-- `imports` names the audit library `AxiomAudit`, which no project module may import
(its constants are not scanned). -/
def importsAuditLibrary (imports : Array Import) : Bool :=
  imports.any (·.module == `AxiomAudit)

/-- The origin defects of the modules of `env`: `moduleOriginDefect?` for every module,
with the `.olean` file that the search path gives for it (`findOLean`; when the audit
runs with `lake env lean`, without `--setup`, this is the lookup of the import), and
every project module that imports `AxiomAudit`. Also returns the number of modules
checked and the number of modules accepted as toolchain modules (outside the project
names and `AxiomAudit`). -/
def moduleOriginDefects (env : Environment) (projectLib toolchainLib : System.FilePath) :
    IO (Nat × Nat × Array String) := do
  let projectLib ← IO.FS.realPath projectLib
  let toolchainLib ← IO.FS.realPath toolchainLib
  let mut out := #[]
  let mut toolchain := 0
  for m in env.header.moduleNames do
    let olean ← IO.FS.realPath (← findOLean m)
    match moduleOriginDefect? m olean projectLib toolchainLib with
    | some why => out := out.push why
    | none => if !(isProjectModule m || m == `AxiomAudit) then toolchain := toolchain + 1
  for (m, idx) in projectModules env do
    if importsAuditLibrary env.header.moduleData[idx]!.imports then
      out := out.push s!"project module {m} imports the audit library AxiomAudit"
  return (env.header.moduleNames.size, toolchain, out)

/-- `none` if module `m` is imported in `env` and declares no constants, else the
reason. -/
def importOnlyDefect? (env : Environment) (m : Name) : Option String :=
  match env.header.moduleNames.idxOf? m with
  | none => some s!"module {m} is not imported"
  | some idx =>
    let cs := env.header.moduleData[idx]!.constNames
    if cs.isEmpty then none
    else some s!"module {m} declares {cs.size} constants, among them {cs[0]!}"

/-- `nativeEqTrue` axioms are named `_private.<Module>.0._native.<cmd>.ax_N`
or `<thm>._native.native_decide.ax_N`. -/
def isNative (ax : Name) : Bool :=
  ax.components.contains `_native

/-- `ax` is a standard axiom or has the name form of a native axiom (`isNative`; the
classification of native axioms is separate). -/
def isAllowedAxiom (ax : Name) : Bool :=
  standardAxioms.contains ax || isNative ax

/-- `some e` if `ty` is syntactically `@Eq Bool e true`. -/
def eqBoolTrue? (ty : Expr) : Option Expr :=
  if ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Bool &&
      ty.appArg!.isConstOf ``Bool.true then
    some ty.appFn!.appArg!
  else none

/-- The constants whose code `c` can run: the value of a definition or opaque
constant, its `@[implemented_by]` target, and `c._unsafe_rec` when the
environment contains it (the implementation of a `partial` function `c`, which
the compiler finds by name, `Compiler.mkUnsafeRecName`; on Lean 4.36 a
`partial` function carries no `@[implemented_by]` attribute).

`@[csimp]` replacements (such as `NormRefine.normalizeConstr_eq_fast`, which
makes compiled code run `normalizeConstrFast` for `normalizeConstr`) are not
followed: the audit requires every `@[csimp]` rule to be a theorem `@f = @g` in
`strictTheorems`, and `scripts/replay.sh` checks that the kernel accepts it as
stored, so the replacement computes the same function as the definition whose
body is followed here. -/
def codeDeps (env : Environment) (c : Name) : Array Name :=
  let fromValue := match env.find? c with
    | some (.defnInfo i) => i.value.getUsedConstants
    | some (.opaqueInfo i) => i.value.getUsedConstants
    | _ => #[]
  let deps := match Compiler.getImplementedBy? env c with
    | some impl => fromValue.push impl
    | none => fromValue
  let unsafeRec := Compiler.mkUnsafeRecName c
  if env.contains unsafeRec then deps.push unsafeRec else deps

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

/-- The two recognized forms of a native axiom (only `.fast` is accepted). -/
inductive NativeKind where
  /-- `f … = true` for a fast checker entry point `f` (`fastCheckers`):
  `Fast.checkProofBoolFast`, `Fast.checkProofClaimBoolFast`, or on the OPB text
  `Fast.checkOPBBoolFast` and `Fast.checkOPBClaimBoolFast`. -/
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

/-- The state of the axiom walk: the final lists (`done`) and the depth-first search
state of Tarjan's algorithm for the constants whose strongly connected component is
still open. -/
structure AxState where
  /-- Final, sorted axiom lists. -/
  done : NameMap (Array Name) := {}
  index : NameMap Nat := {}
  low : NameMap Nat := {}
  stack : Array Name := #[]
  onStack : NameSet := {}
  /-- The axioms that a constant of an open component reaches outside it, or is. -/
  own : NameMap NameSet := {}

/-- The axioms of project constants, cached. -/
abbrev AxM := StateT AxState CoreM

/-- The constants that the type and value of `ci` (or the constructors of an inductive
type) name, and whether `ci` is an axiom. -/
def constDeps (ci : ConstantInfo) : Array Name × Bool :=
  match ci with
  | .axiomInfo v => (v.type.getUsedConstants, true)
  | .defnInfo v => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
  | .thmInfo v => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
  | .opaqueInfo v => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
  | .inductInfo v => (v.type.getUsedConstants ++ v.ctors.toArray, false)
  | .ctorInfo v => (v.type.getUsedConstants, false)
  | .recInfo v => (v.type.getUsedConstants, false)
  | .quotInfo _ => (#[], false)

/-- The value of `k` in `m`, `0` if absent. -/
def natAt (m : NameMap Nat) (k : Name) : Nat := (m.find? k).getD 0

/-- One step of Tarjan's algorithm from `c`. When the component of `c` closes, every
member gets the union of the members' axioms, so the members of a cycle (an inductive
type and its constructors, mutual types) get the same complete list whatever the
order of the queries. A name missing from the environment is an error. -/
partial def axiomsVisit (c : Name) : AxM Unit := do
  let env := (← getEnv).setExporting false
  let i := (← get).index.size
  modify fun s => { s with index := s.index.insert c i, low := s.low.insert c i,
                           stack := s.stack.push c, onStack := s.onStack.insert c }
  let ownModule := match env.getModuleIdxFor? c with
    | some m => isProjectModule env.header.moduleNames[m.toNat]!
    | none => true
  let mut acc : NameSet := {}
  if !ownModule then
    acc := (← collectAxioms c).foldl (·.insert ·) acc
  else
    let some ci := env.find? c | throwError m!"axiomsOf: {c} is not in the environment"
    let (deps, self) := constDeps ci
    if self then acc := acc.insert c
    for d in deps do
      let s ← get
      if let some axs := s.done.find? d then
        acc := axs.foldl (·.insert ·) acc
      else if s.onStack.contains d then
        modify fun s => { s with low := s.low.insert c (min (natAt s.low c) (natAt s.index d)) }
      else
        axiomsVisit d
        let s ← get
        if let some axs := s.done.find? d then acc := axs.foldl (·.insert ·) acc
        else modify fun s => { s with low := s.low.insert c (min (natAt s.low c) (natAt s.low d)) }
  modify fun s => { s with own := s.own.insert c acc }
  let s ← get
  if natAt s.low c == natAt s.index c then
    let mut stack := s.stack
    let mut members : Array Name := #[]
    let mut union : NameSet := {}
    repeat
      let w := stack.back!
      stack := stack.pop
      members := members.push w
      union := ((s.own.find? w).getD {}).foldl (·.insert ·) union
      if w == c then break
    let axs := union.toArray.qsort Name.lt
    set { s with
      stack := stack
      onStack := members.foldl (·.erase ·) s.onStack
      own := members.foldl (·.erase ·) s.own
      done := members.foldl (fun m w => m.insert w axs) s.done }

/-- The axioms that the constant named `c` depends on. In Lean 4.36 `collectAxioms`
takes the axiom list of an imported constant from the list that its module stored in
its `.olean` when it was written (`exportedAxiomsExt`), and meta code of that module
can change the stored list: a `run_cmd` that casts the private extension and filters
`sorryAx` out of the imported entries before the module is written makes
`collectAxioms` report no axiom for a theorem proved by `sorry` in that module. So the
audit walks the types and values of the project constants (and of constants of the
current file) itself, as `collectAxioms` does for the current module, and takes
`collectAxioms`, that is the stored lists, only for constants of the other modules
(the toolchain, after `moduleOriginDefects`). -/
def axiomsOf (c : Name) : AxM (Array Name) := do
  unless (← get).done.contains c do axiomsVisit c
  let some axs := (← get).done.find? c | throwError m!"axiomsOf: no list for {c}"
  return axs

/-- The axioms of the stored copy `ci` of a constant: its own type and value, the
constants they name through `axiomsOf`. Lean's import accepts one theorem name with the
same type from several modules, and `Environment.find?` returns one of the copies; the
audit checks each module's own copies with this function. -/
def axiomsOfInfo (ci : ConstantInfo) : AxM (Array Name) := do
  let (deps, self) := constDeps ci
  let mut acc : NameSet := if self then ({} : NameSet).insert ci.name else {}
  for d in deps do
    acc := (← axiomsOf d).foldl (·.insert ·) acc
  return acc.toArray.qsort Name.lt

/-- The constants that the project modules of `env` store, each module's own copies
(a name stored by two modules occurs twice). -/
def projectCopies (env : Environment) : Array ConstantInfo := Id.run do
  let mut out := #[]
  for (_, idx) in projectModules env do
    out := out ++ env.header.moduleData[idx]!.constants
  return out

/-- `axiomsOf c` with a fresh cache. -/
def axiomsOfConst (c : Name) : CoreM (Array Name) := (axiomsOf c).run' {}

/-- The native axioms among the axioms of `c` (or `c` itself if it is a native
axiom). -/
def nativeAxiomsOf (c : Name) : CoreM (Array Name) := do
  if isNative c then
    if let some (.axiomInfo _) := (← getEnv).find? c then return #[c]
  return (← axiomsOfConst c).filter isNative

/-- Rerun the evaluation that a native axiom of type `ty` asserts: `true` if
`ty` is `@Eq Bool e true` and `Lean.Meta.nativeEqTrue` evaluates `e` to
`true` now. The evaluation uses the currently loaded checker code (the
precompiled checker library must be loaded with `--load-dynlib`); it does not
remove the compiler from the trusted base, and a hand-written axiom of an
accepted type whose evaluation is true is not told apart from one that
`nativeEqTrue` recorded. The axiom that the rerun records is discarded. -/
def reevaluates (ty : Expr) : MetaM Bool := do
  let some e := eqBoolTrue? ty | return false
  withoutModifyingEnv do
    match ← Meta.nativeEqTrue `pbcatcher_audit e with
    | .success _ => return true
    | .notTrue => return false

/-- The classification of a set of native axioms. -/
structure NativeTally where
  /-- Axioms about the fast checker (accepted), with their types, which the audit
  re-evaluates. -/
  fast : Array (Name × Expr) := #[]
  /-- `native_decide` axioms that do not reach the checker (recognized, rejected). -/
  decide : Array Name := #[]
  /-- Axioms that `classifyNative` rejects, with the reason. -/
  rejected : Array (Name × String) := #[]

/-- Classify the native axioms `axs` of `env`. -/
def tallyNative (env : Environment) (axs : List Name) : NativeTally := Id.run do
  let mut t : NativeTally := {}
  for ax in axs do
    match env.find? ax with
    | some (.axiomInfo info) =>
      match classifyNative env info.type with
      | .ok .fast => t := { t with fast := t.fast.push (ax, info.type) }
      | .ok .decide => t := { t with decide := t.decide.push ax }
      | .error r => t := { t with rejected := t.rejected.push (ax, r) }
    | _ => t := { t with rejected := t.rejected.push (ax, "not an axiom of the environment") }
  return t

/-- The reasons to reject a tally: every rejected axiom and every
`native_decide` axiom (the project uses none). Empty means accept. -/
def NativeTally.failures (t : NativeTally) : Array String :=
  t.rejected.map (fun (ax, r) => s!"{ax}: rejected: {r}") ++
  t.decide.map (fun ax => s!"{ax}: native_decide axiom; the project uses none")

/-- `ty` has the form `@f = @g` for constants `f`, `g` (any universe
instantiation), the only form of a `@[csimp]` rule. -/
def constReplacementShape (ty : Expr) : Bool :=
  match ty.eq? with
  | some (_, .const .., .const ..) => true
  | _ => false

/-- The theorem names recorded in the `csimp` extension in any form reachable
from `env`: the global and scoped entries of every imported module, the
global and scoped entries of the current module, and the scoped entries of
every namespace. Local entries of imported modules are not stored anywhere;
`constReplacementShape` covers them. -/
def csimpRecorded (env : Environment) : NameSet := Id.run do
  let ext := Compiler.CSimp.ext.ext
  let add (s : NameSet) : ScopedEnvExtension.Entry Compiler.CSimp.Entry → NameSet
    | .global e => s.insert e.thmName
    | .scoped _ e => s.insert e.thmName
  let mut s : NameSet := {}
  for idx in [0:env.header.moduleNames.size] do
    for e in ext.getModuleEntries env idx do s := add s e
  let st := ext.getState env
  for e in st.newEntries do s := add s e
  for (_, es) in st.scopedEntries.map.toList do
    for e in es.toList do s := s.insert e.thmName
  return s

/-- `c` is a `@[csimp]` candidate: recorded in the extension (`recorded`, or
active in the current scope), or a constant of any kind (theorem, axiom,
definition, `unsafe` definition, `opaque`) of the form `@f = @g`. -/
def csimpCandidate (env : Environment) (recorded : NameSet) (c : Name) : Bool :=
  recorded.contains c || Compiler.hasCSimpAttribute env c ||
    match env.find? c with
    | some info => constReplacementShape info.type
    | none => false

/-- The `@[csimp]` candidates among `cs`, and those of them to be rejected:
every candidate that is not a theorem (`theoremDefect?`), and every theorem
missing from `strict` (by default `strictTheorems`). The exemption by name
applies only to a constant confirmed to be a theorem. -/
def csimpUnlisted (env : Environment) (recorded : NameSet) (cs : Array Name)
    (strict : List Name := strictTheorems) : Array Name × Array Name :=
  let cands := cs.filter (csimpCandidate env recorded)
  (cands, cands.filter fun c => (theoremDefect? env c).isSome || !strict.contains c)

/-- The theorem names of the `@[csimp]` entries (global and scoped) that module `idx`
of `env` stores, whichever module declares the theorem: a module may add `@[csimp]` to a
theorem of another module, for example of the toolchain. -/
def moduleCSimpEntries (env : Environment) (idx : Nat) : Array Name :=
  (Compiler.CSimp.ext.ext.getModuleEntries env idx).map fun
    | .global e => e.thmName
    | .scoped _ e => e.thmName

/-- The theorem names of the `@[csimp]` entries (global and scoped) that the current
module of `env` adds (for the self-test). -/
def currentCSimpEntries (env : Environment) : Array Name :=
  ((Compiler.CSimp.ext.ext.getState env).newEntries.map fun
    | .global e => e.thmName
    | .scoped _ e => e.thmName).toArray

/-- `none` if the `@[csimp]` entry for theorem `thm` that a project module stores is
accepted: `thm` is in `strict` (by default `strictTheorems`); else the reason. -/
def csimpEntryDefect? (thm : Name) (strict : List Name := strictTheorems) : Option String :=
  if strict.contains thm then none
  else some s!"a @[csimp] entry for {thm}, which is not in the strict list"

/-- The theorem-kind failures of the audit, as messages (empty means accept): every
name of `strict` (by default `strictTheorems`) that is not a theorem
(`strictDefects`) and every `@[csimp]` candidate among `cs` that is not a theorem
(`csimpUnlisted`, `theoremDefect?`). `scripts/Axioms.lean` fails on a nonempty
result for the project constants, and `scripts/AxiomsNeg.lean` runs the same
function on its controls. -/
def kindFailures (env : Environment) (recorded : NameSet) (cs : Array Name)
    (strict : List Name := strictTheorems) : Array String :=
  let (cands, _) := csimpUnlisted env recorded cs strict
  (strictDefects env strict).map (fun (c, k) => s!"strict-list name {c} is not a theorem ({k})") ++
  cands.filterMap fun c =>
    (theoremDefect? env c).map fun k => s!"@[csimp] candidate {c} is not a theorem ({k})"

/-- `n` extends `base` by components that each start with `_` (such as `_redArg`,
`_closed_0`, `_lam_1`, the form of the names the compiler gives auxiliaries) or are
numeric. A naming rule: it does not show that the compiler generated `n`. -/
def internalSuffix (base n : Name) : Bool :=
  base.isPrefixOf n && n != base &&
    (n.components.drop base.components.length).all fun
      | .str _ s => s.startsWith "_"
      | _ => true

/-- `n` is one of `normalizerConsts` or extends one of them by such components
(`internalSuffix`; name-based). -/
def normExempt (n : Name) : Bool :=
  normalizerConsts.any fun b => n == b || internalSuffix b n

/-- A closed-term constant extracted by the compiler (`…._closed_N`). -/
def isClosedTerm : Name → Bool
  | .str _ s => s.startsWith "_closed"
  | _ => false

/-- A reference to `n` in compiled code runs the list normalizer or `R`: `n`
is exempt-named and, if it is a closed term, its own compiled body contains
such a reference (the compiler shares closed terms such as `#[]` between
definitions and names them after the first definition that needs them).
Closed terms nested deeper than `fuel` count as references. -/
def normHit (env : Environment) : Nat → Name → Bool
  | 0, n => normExempt n
  | fuel + 1, n =>
    normExempt n &&
      (!isClosedTerm n ||
        match IR.findEnvDecl env n with
        | some d => (IR.collectUsedDecls env [d]).any fun u => u != n && normHit env fuel u
        | none => true)

/-- For a compiled declaration `d` that is not exempt, the first callee that
runs the list normalizer or `R`; `none` if there is none or `d` is exempt. -/
def normalizerCallee? (env : Environment) (d : IR.Decl) : Option Name :=
  if normExempt d.name then none
  else (IR.collectUsedDecls env [d]).find? (fun u => u != d.name && normHit env 8 u)

/-- The result of the normalizer check over the project modules. -/
structure NormScan where
  modules : Nat := 0
  decls : Nat := 0
  exempt : Array Name := #[]
  /-- Compiled declarations that call `normalizeConstrFast` (positive control). -/
  fastUsers : Nat := 0
  /-- (module, declaration, callee) for every flagged declaration. -/
  flagged : Array (Name × Name × Name) := #[]

/-- Run `normalizerCallee?` on every compiled declaration of the project modules. -/
def scanNormalizer (env : Environment) : NormScan := Id.run do
  let mut s : NormScan := {}
  for (modName, idx) in projectModules env do
    s := { s with modules := s.modules + 1 }
    for d in IR.declMapExt.getModuleEntries env idx do
      s := { s with decls := s.decls + 1 }
      if normExempt d.name then s := { s with exempt := s.exempt.push d.name }
      if (IR.collectUsedDecls env [d]).contains fastNormalizer then
        s := { s with fastUsers := s.fastUsers + 1 }
      if let some u := normalizerCallee? env d then
        s := { s with flagged := s.flagged.push (modName, d.name, u) }
  return s

/-- A compiler attribute that replaces or exposes the compiled code of a constant. -/
inductive ImplAttr where
  | implementedBy (target : Name)
  | extern
  /-- `@[export sym]`: the constant's compiled code is also available under the C symbol
  `sym`. -/
  | export (sym : Name)
  deriving BEq, Repr

/-- The `@[implemented_by]`, `@[extern]` and `@[export]` attributes of `c`, each tested on
its own (a constant may carry several; the audit counts each). `@[init]` and `@[builtin_init]` are
not looked up per constant, since a constant may carry both and a module may store an
entry for a constant of another module: the audit reads every entry that a module
stores (`moduleInitEntries`, `initEntryDefect?`). -/
def nativeImplAttrs (env : Environment) (c : Name) : Array ImplAttr :=
  (match Compiler.getImplementedBy? env c with
    | some t => #[ImplAttr.implementedBy t]
    | none => #[]) ++
  (if isExtern env c then #[ImplAttr.extern] else #[]) ++
  (match getExportNameFor? env c with
    | some sym => #[ImplAttr.export sym]
    | none => #[])

/-- `none` unless `c` is named `base._unsafe_rec` (`Compiler.isUnsafeRecName?`), the name
under which the compiler looks for the code of `base` before it uses `base` itself
(`getDeclInfo?` in `Lean/Compiler/LCNF/ToDecl.lean`); then the reason for rejecting it,
unless `c` is a definition with safety `partial` and `base` exists, the kind that Lean
4.36 generates for recursive and `partial` definitions. A hand-written `unsafe def` or a
non-recursive `partial def` under that name (which Lean adds as a safe definition)
replaces the compiled code of a total `base` without `@[implemented_by]`
(control U1 of `scripts/AxiomsNeg.lean`). The rule is by name and kind; it does not compare
the code of `c` with `base`. -/
def unsafeRecDefect? (env : Environment) (c : Name) : Option String :=
  match Compiler.isUnsafeRecName? c with
  | none => none
  | some base =>
    if !env.contains base then some s!"{c} has no base constant {base}"
    else match env.find? c with
      | some (.defnInfo i) =>
        if i.safety == .partial then none
        else some s!"`{c}` has kind {constKind (.defnInfo i)}, not a partial definition"
      | some info => some s!"`{c}` has kind {constKind info}, not a partial definition"
      | none => some s!"{c} is missing from the environment"

/-- The initialization entries `(decl, fn)` that module `idx` of `env` stores for the
`init` and the `builtin_init` attribute, from its `.olean` data and its IR data
(`runInitAttrForMod` in `Lean/Compiler/InitAttr.lean` runs the `init` entries of
both), without duplicates. A constant may have an entry of each attribute, and a
module may store an entry for a constant of another module. `fn` is anonymous for an
initializer of type `IO Unit` (`isIOUnitRegularInitFn`, `isIOUnitBuiltinInitFn`). -/
def moduleInitEntries (env : Environment) (idx : Nat) : Array (Name × Name × Bool) := Id.run do
  let mut out := #[]
  for (attr, builtin) in [(regularInitAttr, false), (builtinInitAttr, true)] do
    for (d, fn) in attr.ext.getModuleEntries env idx ++ attr.ext.getModuleIREntries env idx do
      unless out.contains (d, fn, builtin) do out := out.push (d, fn, builtin)
  return out

/-- The initialization entries `(decl, fn, builtin)` of the current module of `env`, for
the `init` and the `builtin_init` attribute (for the self-test). -/
def currentInitEntries (env : Environment) : Array (Name × Name × Bool) := Id.run do
  let mut out := #[]
  for (attr, builtin) in [(regularInitAttr, false), (builtinInitAttr, true)] do
    for (d, fn) in (attr.ext.getState env).2.toList do
      unless out.contains (d, fn, builtin) do out := out.push (d, fn, builtin)
  return out

/-- The reason for rejecting the initialization entry `(decl, fn)` of a project module
(`builtin`: an `@[builtin_init]` entry). Every `@[init]` and `@[builtin_init]` entry is
rejected, those of type `IO Unit` (`fn` anonymous) included: with `@[init f]` on a
definition, compiled code in an importing module reads the value that `f` returns
instead of the definition's value, and an initializer runs arbitrary code at import.
`scripts/Axioms.lean` applies it to every entry of every project module, the root
included. The result is an `Option` so that a scratch copy can disable the check. -/
def initEntryDefect? (decl fn : Name) (builtin : Bool) : Option String :=
  let attr := if builtin then "@[builtin_init]" else "@[init]"
  some (if fn.isAnonymous then s!"{attr} entry for {decl}, an initializer of type IO Unit"
    else s!"{attr} entry for {decl} with the initialization function {fn}")

/-- `none` if the project axiom `c` may stay: its name has the form of a native axiom
(`isNative`); `scripts/Axioms.lean` then adds it to the native axioms that are
classified (`classifyNative`) and re-evaluated, used by a theorem or not. Else the
reason. -/
def projectAxiomDefect? (c : Name) : Option String :=
  if isNative c then none else some s!"{c} is a project axiom that is not a native axiom"

/-- For the safe definitions and safe `opaque` constants among the stored copies `cs`,
the pairs (constant, axiom) of `axiomsOfInfo` with an axiom that `isAllowed` rejects, the
native axioms they depend on, and the number of constants scanned. -/
def defAxiomDefects (cs : Array ConstantInfo) (isAllowed : Name → Bool) :
    AxM (Array (Name × Name) × Array Name × Nat) := do
  let mut bad := #[]
  let mut natives := #[]
  let mut scanned := 0
  for ci in cs do
    let c := ci.name
    let scan : Bool := match ci with
      | .defnInfo i => i.safety == .safe
      | .opaqueInfo i => !i.isUnsafe
      | _ => false
    if scan then
      scanned := scanned + 1
      for ax in ← axiomsOfInfo ci do
        if isNative ax then
          unless natives.contains ax do natives := natives.push ax
        unless isAllowed ax do bad := bad.push (c, ax)
  return (bad, natives, scanned)

/-! ### Constructor-index functions generated by Lean

In Lean 4.36 (not yet in 4.30), `Lean.mkCtorIdx` (`src/lean/Lean/Meta/Constructions/CtorIdx.lean`)
gives every inductive type `T` whose number of constructors is not 1 a safe definition
`T.ctorIdx : … → T … → Nat` (a `casesOn` that returns the constructor index) and an
`unsafe` definition `T.ctorIdx._impl` that reads the runtime constructor tag
(`getObjTagNat`), and sets `@[implemented_by T.ctorIdx._impl] T.ctorIdx`. The audit
accepts such a pair only if it meets the generator's eligibility conditions, carries no
other compiler attribute, and both values are exactly the generator's terms. The two
functions below rebuild these terms with the generator's construction steps (public
`Lean.Meta` functions only; the generator itself is not called) and `ctorIdxPairDefect?`
compares them with `==` (`Expr` equality up to binder names and binder annotations). A
later Lean version that generates other terms makes the comparison fail, so the audit
then rejects the pairs instead of accepting them. -/

open Meta in
/-- The value of `T.ctorIdx` as `Lean.mkCtorIdx` builds it (Lean 4.36.0, lines 89-115 of
`CtorIdx.lean`): `fun params indices x => T.casesOn (motive := fun indices x => Nat)
params indices x (fun fields => 0) … (fun fields => k-1)`, and `0` for one constructor. -/
def generatedCtorIdxValue (info : InductiveVal) : MetaM Expr := do
  let us := info.levelParams.map mkLevelParam
  forallBoundedTelescope info.type (info.numParams + info.numIndices) fun xs _ => do
  withImplicitBinderInfos xs do
    let params : Array Expr := xs[:info.numParams]
    let indices : Array Expr := xs[info.numParams:]
    let indType := mkAppN (mkConst info.name us) xs
    let natType := mkConst ``Nat
    withLocalDeclD `x indType fun x => do
      let value ← if info.numCtors = 1 then
        pure (mkRawNatLit 0)
      else
        let motive ← mkLambdaFVars (indices.push x) natType
        let mut value := mkConst (mkCasesOnName info.name) (Level.one :: us)
        value := mkAppN value params
        value := mkApp value motive
        value := mkAppN value indices
        value := mkApp value x
        for c in info.ctors do
          let cInfo ← getConstInfoCtor c
          let cType ← instantiateForall cInfo.type params
          let alt ← forallBoundedTelescope cType cInfo.numFields fun ys _ =>
            mkLambdaFVars ys <| mkRawNatLit cInfo.cidx
          value := mkApp value alt
        pure value
      mkLambdaFVars (xs.push x) value

open Meta in
/-- The value of `T.ctorIdx._impl` as `mkCtorIdxImpl` builds it (lines 40-48 of
`CtorIdx.lean`) for the type `declType` of `T.ctorIdx`:
`fun params indices x => getObjTagNat x`. -/
def generatedCtorIdxImplValue (declType : Expr) : MetaM Expr :=
  forallTelescope declType fun args _ => do
    let discr := args[args.size - 1]!
    let indType ← inferType discr
    mkLambdaFVars args (mkApp2 (mkConst ``getObjTagNat [← getLevel indType]) indType discr)

/-- `none` if `@[implemented_by impl] c` has the form that `Lean.mkCtorIdx` generates (the
audit cannot see who added a pair, only that it equals the generator's terms), else the
reason for rejecting it:

* names: `c = T.ctorIdx`, `impl = T.ctorIdx._impl`;
* eligibility, as in the generator (lines 84-87 and 129-131 of `CtorIdx.lean`): `T` is an
  inductive type that is not a proposition former (`isPropFormerType`), whose `casesOn`
  eliminates into `Type` (it has one more level parameter than `T`), whose number of
  constructors is not 1, and that is not a runtime builtin type
  (`Compiler.LCNF.isRuntimeBuiltinType`);
* attributes: neither `c` nor `impl` carries `@[extern]` or `@[export]` (the generator adds
  neither);
* kinds: `T.ctorIdx` a safe and `impl` an `unsafe` definition, both with the level
  parameters of `T`, `impl` with the type of `T.ctorIdx`;
* terms: the type of `T.ctorIdx` and both values equal (`==`) to the generator's terms
  (`generatedCtorIdxValue`, `generatedCtorIdxImplValue`). -/
def ctorIdxPairDefect? (c impl : Name) : MetaM (Option String) := do
  let env ← getEnv
  let .str T "ctorIdx" := c | return some "not named T.ctorIdx"
  unless impl == Name.str c "_impl" do return some "target is not named T.ctorIdx._impl"
  let some (.inductInfo info) := env.find? T | return some "T is not an inductive type"
  if ← Meta.isPropFormerType info.type then return some "T is a proposition former"
  let some casesOnInfo := env.find? (mkCasesOnName T) | return some "T has no casesOn"
  unless casesOnInfo.levelParams.length > info.levelParams.length do
    return some "T.casesOn does not eliminate into Type"
  if info.numCtors == 1 then return some "T has one constructor (no _impl is generated)"
  if Compiler.LCNF.isRuntimeBuiltinType T then
    return some "T is a runtime builtin type (no _impl is generated)"
  for n in [c, impl] do
    if isExtern env n then return some s!"{n} carries @[extern]"
    if (getExportNameFor? env n).isSome then return some s!"{n} carries @[export]"
  let some (.defnInfo d) := env.find? c | return some "T.ctorIdx is not a definition"
  unless d.safety == .safe do return some "T.ctorIdx is not safe"
  let some (.defnInfo di) := env.find? impl | return some "T.ctorIdx._impl is not a definition"
  unless di.safety == .unsafe do return some "T.ctorIdx._impl is not unsafe"
  unless d.levelParams == info.levelParams && di.levelParams == info.levelParams do
    return some "level parameters differ from those of T"
  unless di.type == d.type do return some "T.ctorIdx._impl has another type than T.ctorIdx"
  let v ← generatedCtorIdxValue info
  unless d.type == (← Meta.inferType v) do
    return some "the type of T.ctorIdx is not the generator's type"
  unless d.value == v do
    return some "the value of T.ctorIdx is not the generator's term"
  unless di.value == (← generatedCtorIdxImplValue d.type) do
    return some "the value of T.ctorIdx._impl is not the generator's term"
  return none

end PBCatcher.AxiomAudit
