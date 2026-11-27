/-
Axiom audit for the whole project.

Run after `lake build`, with the precompiled checker library loaded (`.so` in
place of `.dylib` on Linux):

    lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib scripts/Axioms.lean

Every theorem of the project may depend only on `propext`, `Classical.choice`,
`Quot.sound` and the per-use `_native.*.ax_N` axioms that `Lean.Meta.nativeEqTrue`
introduces for native evaluation. Anything else (in particular `sorryAx`)
fails the run with a nonzero exit code. The axioms of a project constant are
collected by walking its stored type and value (`PBCatcher.AxiomAudit.axiomsOf`),
not from the axiom lists that Lean 4.36 stores in each `.olean` file: for an
imported constant `collectAxioms` reads the stored list, and meta code of its
module can change that list. `collectAxioms` is used for toolchain constants only.
Each project module's own stored copies are checked (`axiomsOfInfo`): Lean's import
accepts one theorem name with the same type from several modules, and
`Environment.find?` returns only one of the copies.

The theorems in `strictTheorems` (`scripts/AxiomAudit.lean`: the fast path
equals the verified checker, the soundness corollaries of the fast checker
and of its entry points on the OPB text, the OPB parser and normal-form
theorems, and the `@[csimp]` rules that the compiler applies to the checker code:
`NormRefine.normalizeConstr_eq_fast` and the stack-safe runtime forms of
recursive definitions such as `Reflect.mkDBRec_eq_tr`) must not use native
evaluation either:
they may depend only on `propext`, `Classical.choice` and `Quot.sound`.
Each of them must be a theorem (`ConstantInfo.thmInfo`,
`PBCatcher.AxiomAudit.strictDefects`): an `unsafe def` may refer to itself, so
the axiom collection finds no axiom in it although nothing proves its type;
definitions and `opaque` constants are rejected as well, since the list names
theorems.

Every `@[csimp]` candidate of the project must be in `strictTheorems`, so a
compiler replacement rule cannot rest on native evaluation: every constant of
the form `@f = @g` (the only form Lean accepts for `@[csimp]`; Lean accepts it
on a theorem, an axiom, a definition, an `unsafe` definition or an `opaque`) and
every constant recorded in the `csimp` extension, global or scoped. The shape
test covers `local` attributes, which leave no trace in an importing module.
Every such candidate must also be a theorem; the exemption by name applies only
after that (`PBCatcher.AxiomAudit.csimpUnlisted`): the shape check rejects
unlisted or non-theorem replacement candidates. The run fails on every
theorem-kind failure that `PBCatcher.AxiomAudit.kindFailures` reports. Every
`@[csimp]` entry that a project module stores must name a theorem of the strict
list, also when the theorem belongs to another module, such as the toolchain
(`PBCatcher.AxiomAudit.csimpEntryDefect?`). A constant named `f._unsafe_rec`,
the name under which the compiler looks for the code of `f`, must be a
definition with safety `partial` beside an existing `f`, the kind that Lean
generates for recursive and `partial` definitions
(`PBCatcher.AxiomAudit.unsafeRecDefect?`); the rule is by name and kind.

Every native axiom is classified by `PBCatcher.AxiomAudit.classifyNative`:
its type must be syntactically `@Eq Bool e true`, and either `e` is an
application of a fast checker entry point (`Fast.checkProofBoolFast`,
`Fast.checkProofClaimBoolFast`, or on the OPB text `Fast.checkOPBBoolFast`
and `Fast.checkOPBClaimBoolFast`), or `e` is a `Decidable.decide` term
(`native_decide`) that does not reach any checker entry point or step loop
through definition bodies. Every native axiom about the fast checker is then
checked by `PBCatcher.AxiomAudit.reevaluates`: the evaluation it asserts is
rerun with `Lean.Meta.nativeEqTrue` and must return `true`, so a hand-written
axiom with the right name and type shape but a false evaluation fails the run.
The rerun uses the currently loaded checker code, and the compiler stays in
the trusted base; a hand-written axiom of an accepted type whose evaluation is
true is not told apart from one that `nativeEqTrue` recorded. Every project
axiom must be a native axiom (`PBCatcher.AxiomAudit.projectAxiomDefect?`), and it
joins the classified and re-evaluated axioms whether a theorem uses it or not;
the safe definitions and `opaque` constants of the project are scanned with
`axiomsOf` as well (`PBCatcher.AxiomAudit.defAxiomDefects`), with the same
allowed axioms. Any other native axiom fails the run, and so does
any native axiom of the second kind: the witness and exhaustive-search checks
of the applications use kernel evaluation (`decide`, `decide +kernel`), so
the project has no `native_decide` axiom. `scripts/AxiomsNeg.lean` checks
each decision function of this audit on positive and negative controls.

No project constant may carry `@[implemented_by]` other than constructor-index
functions `T.ctorIdx` of the form that Lean generates for inductive types (the
audit checks each against the generator's terms), and none may carry `@[extern]`
or `@[export]` (the attributes are tested independently). No project module may
store an `@[init]` or `@[builtin_init]` entry: the audit reads every entry that a
project module stores (the root included, both attributes, `.olean` and IR data,
`PBCatcher.AxiomAudit.moduleInitEntries`), since a constant may carry both
attributes and a module may store an entry for a constant of another module, and
rejects each (`PBCatcher.AxiomAudit.initEntryDefect?`), initializers of type
`IO Unit` included. With `@[init f]` on a definition, compiled code in an
importing module reads the value that `f` returns instead of the definition's
value. The entry reader is checked on the imported toolchain modules, which have
entries.
Lean 4.36 gives every inductive type `T` whose number of constructors is not 1 a
safe `T.ctorIdx` (a `casesOn` returning the constructor index) implemented by an
`unsafe` `T.ctorIdx._impl` that reads the runtime constructor tag; the audit
accepts such a pair only if it meets the generator's eligibility conditions,
carries no `@[extern]` or `@[export]`, and both values are exactly the
generator's terms (`PBCatcher.AxiomAudit.ctorIdxPairDefect?`); it cannot see who
added a pair, only that it equals what the generator builds. These pairs are
counted separately.
Otherwise compiled code of the project runs its own definitions, apart from the
`@[csimp]` rules above, whose replacements are proved equal.

The normalizer check concerns speed, not soundness: the `@[csimp]` rule only
affects definitions compiled after it, so a definition compiled without it in
scope would run the list normalizer (roughly cubic). No compiled declaration
of any project module may call `normalizeConstr`, `normalizeConstr.go` or the
proof-side `NormRefine.R`, except these three and constants whose names extend
theirs by components that start with `_` (a naming rule: the form of the names
the compiler gives auxiliaries, not a proof that the compiler generated them). A reference to a closed term named after them (the compiler
shares closed terms such as `#[]` between definitions and names them after
the first user) counts only if the closed term itself calls one of them.

The audit scans the modules of the project, including the tests that the build
imports, but not the audit scripts themselves and not files outside the package:
`PBCatcher.AxiomAudit.isProjectModule` selects a module `m` by
``m.getRoot == `PBCatcher || m == `PBCatcherKernel``. Each check fails if it scans
no project module or no declaration. Since the other modules are not scanned,
every imported module must be a project module or the audit library `AxiomAudit`
whose `.olean` file lies in `.lake/build/lib/lean`, or a module whose `.olean`
file lies in the toolchain's `lib/lean` (recognized by the location of the file,
not by a name prefix), and no project module may import `AxiomAudit`
(`PBCatcher.AxiomAudit.moduleOriginDefects`); a module of another library root or
of a required package fails the run.

The audit reads the declarations as they are stored in the `.olean` files. It
does not check that the kernel accepted them: a theorem added with
`set_option debug.skipKernelTC true` or `addDeclWithoutChecking` is stored as a
theorem and can pass the checks here (a forged theorem of the form `@f = @g`
fails the `@[csimp]` shape check). `scripts/replay.sh` rejects stored
declarations of the project that the kernel does not accept (other than
`unsafe` and `partial` ones, which `leanchecker` skips): it replays the
declarations of each project `.olean` file with `leanchecker` and fails if the
build directory contains module-system
part files (`.olean.server`, `.olean.private`), which `leanchecker` would replay
in place of the `.olean`; the toolchain modules are taken as given, and the
replay runs the same kernel, so it is not an independent verifier. The replay
says nothing about compiler state or the shared library. The audit deletes
`.lake/build/audit_project_modules.txt` when it starts and, after its checks
pass, writes the names of the project modules to it (one per line), the list
that `scripts/replay.sh` replays and compares with the `.olean` files (if the
import of the project fails, the command stops before the deletion and an older
list stays). The root
module `PBCatcher` is not replayed (`leanchecker` reads an argument as a name
prefix, and the prefix `PBCatcher` selects every `PBCatcher.*` module), so the
audit fails unless it declares no constants
(`PBCatcher.AxiomAudit.importOnlyDefect?`).

Scope: for the project as CI builds it from the tracked sources, this audit,
`scripts/replay.sh` and their controls detect disallowed axioms of theorems,
safe definitions and safe `opaque` constants (including native axioms of another form or
whose evaluation is not true when rerun), project axioms that are not native
axioms, a strict-list name or `@[csimp]` rule that is not a theorem, a
`@[csimp]` entry of a project module for a theorem outside the strict list, a
stored declaration that the kernel does not accept, `@[implemented_by]`
outside the generated `T.ctorIdx` pairs, `@[extern]`, `@[export]`, a constant
named `f._unsafe_rec` that is not a `partial` definition (by name and kind),
`@[init]` and `@[builtin_init]` entries, imported modules from outside the project build and
the toolchain, and module-system part files. Strict-list theorems are
identified by name and kind, not by statement. Not covered: arbitrary code that
a project module runs at elaboration time (meta code can change the
environment, compiler state or files; `scripts/tripwire.sh` detects only a
first use of the constructs it lists), transient attribute changes (Lean
accepts a second `attribute [implemented_by g] f`, so code compiled in between
can use another target than the final state that the audit reads), the
toolchain itself (kernel, compiler and shipped modules), the correspondence of
the shared library to the sources beyond what the checks above test, and
theorems that users produce in their own files.
-/
import PBCatcher
import AxiomAudit

set_option maxHeartbeats 0

open Lean PBCatcher.AxiomAudit

def allowed : List Name := standardAxioms

def isAllowed (ax : Name) : Bool := isAllowedAxiom ax

run_cmd do
  -- a run that fails after this point leaves no module list for the kernel replay
  -- (scripts/replay.sh); a failed import of the project stops the command before it
  if ← System.FilePath.pathExists ".lake/build/audit_project_modules.txt" then
    IO.FS.removeFile ".lake/build/audit_project_modules.txt"
  let env ← getEnv
  let missing := missingNames env
  unless missing.isEmpty do
    throwError m!"audit constants missing from the environment: {missing}"
  let mods := projectModules env
  if mods.isEmpty then
    throwError "no project module in the environment (the audit sees no data)"
  let mut consts : Array Name := #[]
  for (_, idx) in mods do
    consts := consts ++ env.header.moduleData[idx]!.constNames
  -- the axioms of each project module's own stored copy of a constant (a name may be
  -- stored by two modules, and `env.find?` returns one copy), by walking types and
  -- values (`axiomsOfInfo`, `axiomsOf`), not from the axiom lists stored in the
  -- project's `.olean` files; the strict list by name as well
  let copies := projectCopies env
  let (thmAxs, strictAxs, (defBad, defNatives, defScanned)) ← Elab.Command.liftCoreM <|
    (do
      let mut thm : Array (Name × Array Name) := #[]
      for ci in copies do
        if let .thmInfo _ := ci then thm := thm.push (ci.name, ← axiomsOfInfo ci)
      let strict ← strictTheorems.toArray.mapM fun c => return (c, ← axiomsOf c)
      let d ← defAxiomDefects copies isAllowed
      return (thm, strict, d) : AxM _).run' {}
  let mut theorems : Nat := 0
  let mut names : NameSet := {}
  let mut native : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  let mut nativeAxs : NameSet := {}
  let mut csimpThms : Array Name := #[]
  for (c, axs) in thmAxs do
    theorems := theorems + 1
    unless names.contains c do
      names := names.insert c
      if Compiler.hasCSimpAttribute env c then csimpThms := csimpThms.push c
    for ax in axs do
      if isNative ax then
        native := native + 1
        nativeAxs := nativeAxs.insert ax
      unless isAllowed ax do bad := bad.push (c, ax)
  if theorems == 0 then
    throwError "no theorem in the project modules (the audit sees no data)"
  logInfo m!"axiom audit: {theorems} stored theorem copies ({names.size} names; a name stored by two modules is checked in each), {native} nativeEqTrue uses, {bad.size} disallowed axioms"
  -- every project axiom must be a native axiom; it joins the native axioms that are
  -- classified and re-evaluated below, used by a theorem or not
  let mut projectAxioms : Nat := 0
  let mut axiomBad : Array String := #[]
  for c in consts do
    if let some (.axiomInfo _) := env.find? c then
      projectAxioms := projectAxioms + 1
      match projectAxiomDefect? c with
      | none => nativeAxs := nativeAxs.insert c
      | some why => axiomBad := axiomBad.push why
  -- the axioms of the safe definitions and opaque constants (computed above), the same
  -- allowed set
  for ax in defNatives do nativeAxs := nativeAxs.insert ax
  logInfo m!"axiom and definition audit: {projectAxioms} project axioms, {axiomBad.size} not native axioms; {defScanned} safe definitions and opaque constants scanned: {defBad.size} disallowed axioms, {defNatives.size} native axioms"
  let mut strictBad : Array (Name × Name) := #[]
  -- every stored copy of a strict-list name, and the copy that `env.find?` returns
  for (c, axs) in strictAxs ++ thmAxs.filter (strictTheorems.contains ·.1) do
    for ax in axs do
      unless allowed.contains ax do strictBad := strictBad.push (c, ax)
  logInfo m!"refinement audit: {strictTheorems.length} theorems, {strictBad.size} axioms outside propext, Classical.choice, Quot.sound"
  let strictKind := strictDefects env
  logInfo m!"strict list kind audit: {strictTheorems.length} names, {strictTheorems.length - strictKind.size} theorems, {strictKind.size} not theorems"
  let csimpUnlistedAttr := csimpThms.filter (!strictTheorems.contains ·)
  logInfo m!"csimp audit: {csimpThms.size} project @[csimp] theorems, {csimpUnlistedAttr.size} not in the strict list"
  let recorded := csimpRecorded env
  let (csimpCands, csimpUnlistedShape) := csimpUnlisted env recorded consts
  let csimpKind := csimpCands.filterMap fun c => (theoremDefect? env c).map (c, ·)
  logInfo m!"csimp shape audit: {mods.size} project modules, {consts.size} constants scanned, {csimpCands.size} of the form @f = @g or recorded as csimp, {csimpKind.size} not theorems, {csimpUnlistedShape.size} not theorems or not in the strict list"
  let kindFails := kindFailures env recorded consts
  logInfo m!"theorem-kind audit: {kindFails.size} failures (strict-list names and @[csimp] candidates that are not theorems)"
  let rootDefect := importOnlyDefect? env rootModule
  logInfo m!"root module audit: {rootModule}: {rootDefect.getD "declares no constants"} (scripts/replay.sh does not replay it)"
  let tally := tallyNative env nativeAxs.toList
  logInfo m!"native axiom audit: {nativeAxs.size} distinct native axioms, {tally.fast.size} about the fast checker, {tally.decide.size} native_decide checks that do not reach the checker, {tally.rejected.size} rejected"
  logInfo m!"native_decide audit: {tally.decide.size} native_decide axioms (0 allowed)"
  -- re-evaluate exactly the axioms that the tally accepted as fast-checker axioms
  let fastAxs := tally.fast
  let mut notTrue : Array Name := #[]
  for (ax, ty) in fastAxs do
    unless (← Elab.Command.liftTermElabM (reevaluates ty)) do notTrue := notTrue.push ax
  logInfo m!"re-evaluation audit: {fastAxs.size} native axioms re-evaluated, {fastAxs.size - notTrue.size} true, {notTrue.size} not true"
  let scan := scanNormalizer env
  logInfo m!"normalizer audit: {scan.fastUsers} compiled declarations call normalizeConstrFast, {scan.flagged.size} call the list normalizer or NormRefine.R"
  logInfo m!"normalizer declaration audit: {scan.modules} project modules, {scan.decls} compiled declarations scanned, {scan.exempt.size} exempt ({", ".intercalate (normalizerConsts.map toString)} and names under them that extend theirs by `_` components), {scan.flagged.size} flagged"
  let mut genCtorIdx : Array Name := #[]
  let mut implBy : Array (Name × Name × String) := #[]
  let mut externs : Array Name := #[]
  let mut exports : Array (Name × Name) := #[]
  for c in consts do
    for attr in nativeImplAttrs env c do
      match attr with
      | .implementedBy t =>
        match ← Elab.Command.liftTermElabM (ctorIdxPairDefect? c t) with
        | none => genCtorIdx := genCtorIdx.push c
        | some why => implBy := implBy.push (c, t, why)
      | .extern => externs := externs.push c
      | .export sym => exports := exports.push (c, sym)
  logInfo m!"implemented_by/extern/export audit: {mods.size} project modules, {consts.size} constants scanned, {genCtorIdx.size} ctorIdx pairs of the generated form (each checked against the generator's terms), {implBy.size} other @[implemented_by], {externs.size} @[extern], {exports.size} @[export]"
  -- constants named `f._unsafe_rec` must be partial definitions as Lean generates them
  let mut unsafeRecs : Nat := 0
  let mut unsafeRecBad : Array String := #[]
  for c in consts do
    if (Compiler.isUnsafeRecName? c).isSome then unsafeRecs := unsafeRecs + 1
    if let some why := unsafeRecDefect? env c then unsafeRecBad := unsafeRecBad.push why
  logInfo m!"_unsafe_rec audit: {unsafeRecs} project constants named f._unsafe_rec, {unsafeRecBad.size} not partial definitions or without base"
  -- every @[csimp] entry that a project module stores, for a theorem of any module
  let mut csimpEntries : Nat := 0
  let mut csimpEntryBad : Array (Name × String) := #[]
  for (m, idx) in mods do
    for thm in moduleCSimpEntries env idx do
      csimpEntries := csimpEntries + 1
      if let some why := csimpEntryDefect? thm then csimpEntryBad := csimpEntryBad.push (m, why)
  logInfo m!"csimp entry audit: {csimpEntries} @[csimp] entries stored by project modules, {csimpEntryBad.size} for a theorem outside the strict list"
  -- every @[init]/@[builtin_init] entry of every project module, the root included
  let mut inits : Array (Name × String) := #[]
  for (m, idx) in mods do
    for (decl, fn, builtin) in moduleInitEntries env idx do
      if let some why := initEntryDefect? decl fn builtin then inits := inits.push (m, why)
  -- data control: the entry reader sees the entries of the imported modules
  let mut importedInits : Nat := 0
  for idx in [0:env.header.moduleNames.size] do
    importedInits := importedInits + (moduleInitEntries env idx).size
  logInfo m!"init audit: {mods.size} project modules scanned, {inits.size} @[init]/@[builtin_init] entries (none allowed); {importedInits} entries in all imported modules (data control)"
  let projectLib : System.FilePath := ".lake/build/lib/lean"
  -- the toolchain of the running `lean` binary (parent of its `bin` directory)
  let toolchainLib ← getLibDir (← getBuildDir)
  let (originChecked, originToolchain, originBad) ← moduleOriginDefects env projectLib toolchainLib
  logInfo m!"module origin audit: {originChecked} imported modules checked ({mods.size} project modules and AxiomAudit in {projectLib}, {originToolchain} in {toolchainLib}), {originBad.size} defects"
  unless bad.isEmpty do
    throwError m!"disallowed axioms: {bad.toList}"
  unless axiomBad.isEmpty do
    throwError m!"project axioms that are not native axioms: {axiomBad.toList}"
  unless defBad.isEmpty do
    throwError m!"disallowed axioms of safe definitions or opaque constants: {defBad.toList}"
  unless strictBad.isEmpty do
    throwError m!"disallowed axioms in refinement theorems: {strictBad.toList}"
  unless kindFails.isEmpty do
    throwError m!"strict-list names or @[csimp] candidates (form @f = @g, or recorded local/scoped/global) that are not theorems: {kindFails.toList}"
  if let some why := rootDefect then
    throwError m!"the root module is not import-only, and scripts/replay.sh does not replay it: {why}"
  unless csimpUnlistedAttr.isEmpty do
    throwError m!"@[csimp] theorems missing from the strict list: {csimpUnlistedAttr.toList}"
  if csimpThms.isEmpty then
    throwError "no project @[csimp] theorem found (expected NormRefine.normalizeConstr_eq_fast)"
  unless csimpUnlistedShape.isEmpty do
    throwError m!"@[csimp] candidates (form @f = @g, or recorded local/scoped/global) missing from the strict list: {csimpUnlistedShape.toList}"
  unless csimpCands.contains `PBCatcher.NormRefine.normalizeConstr_eq_fast do
    throwError "csimp shape audit does not see NormRefine.normalizeConstr_eq_fast (audit sees no data)"
  unless tally.rejected.isEmpty do
    throwError m!"rejected native axioms: {tally.rejected.toList}"
  unless tally.decide.isEmpty do
    throwError m!"native_decide axioms (the project must use none): {tally.decide.toList}"
  if tally.fast.isEmpty then
    throwError "no native axiom about the fast checker found (audit sees no data)"
  unless notTrue.isEmpty do
    throwError m!"native axioms whose evaluation is not true when rerun: {notTrue.toList}"
  unless scan.flagged.isEmpty do
    throwError m!"compiled code calls the list normalizer or NormRefine.R (import PBCatcher.NormalizeRefine before these definitions): {scan.flagged.toList}"
  if scan.decls == 0 then
    throwError "no compiled declaration in the project modules (normalizer audit sees no data)"
  if scan.fastUsers == 0 then
    throwError "no compiled declaration calls normalizeConstrFast (normalizer audit sees no data)"
  unless implBy.isEmpty && externs.isEmpty do
    throwError m!"project constants with @[implemented_by] other than a generated ctorIdx pair (constant, target, reason): {implBy.toList}; with @[extern]: {externs.toList}"
  unless exports.isEmpty do
    throwError m!"project constants with @[export] (constant, symbol): {exports.toList}"
  if defScanned == 0 then
    throwError "no safe definition or opaque constant scanned (definition audit sees no data)"
  if unsafeRecs == 0 then
    throwError "no project constant named f._unsafe_rec (_unsafe_rec audit sees no data)"
  unless unsafeRecBad.isEmpty do
    throwError m!"constants named f._unsafe_rec that are not partial definitions as Lean generates them: {unsafeRecBad.toList}"
  unless csimpEntryBad.isEmpty do
    throwError m!"@[csimp] entries of project modules for theorems outside the strict list (module, reason): {csimpEntryBad.toList}"
  if csimpEntries == 0 then
    throwError "no @[csimp] entry stored by a project module (csimp entry audit sees no data)"
  unless inits.isEmpty do
    throwError m!"@[init] or @[builtin_init] entries of project modules (module, entry): {inits.toList}"
  if importedInits == 0 then
    throwError "the init entry reader sees no entry in any imported module (init audit sees no data)"
  if consts.isEmpty then
    throwError "no constant in the project modules (implemented_by/extern audit sees no data)"
  unless originBad.isEmpty do
    throwError m!"imported modules outside the project build and the toolchain, or project modules that import AxiomAudit: {originBad.toList}"
  if originToolchain == 0 then
    throwError "the module origin audit sees no toolchain module (audit sees no data)"
  -- every check passed: the module list for the kernel replay (scripts/replay.sh)
  let replayList := ".lake/build/audit_project_modules.txt"
  IO.FS.writeFile replayList (String.join (mods.toList.map fun (m, _) => s!"{m}\n"))
  logInfo m!"replay list: {mods.size} project modules written to {replayList}; scripts/replay.sh replays {mods.size - 1} of them (all but the import-only root {rootModule})"
