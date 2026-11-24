/-
Axiom audit for the whole project.

Run after `lake build`, with the precompiled checker library loaded (`.so` in
place of `.dylib` on Linux):

    lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib scripts/Axioms.lean

Every theorem of the project may depend only on `propext`, `Classical.choice`,
`Quot.sound` and the per-use `_native.*.ax_N` axioms that `Lean.Meta.nativeEqTrue`
introduces for native evaluation. Anything else (in particular `sorryAx`)
fails the run with a nonzero exit code.

The theorems in `strictTheorems` (`scripts/AxiomAudit.lean`: the fast path
equals the verified checker, the soundness corollaries of the fast checker
and of its entry points on the OPB text, the OPB parser and normal-form
theorems, and the `@[csimp]` rules that the compiler applies to the checker code:
`NormRefine.normalizeConstr_eq_fast` and the stack-safe runtime forms of
recursive definitions such as `Reflect.mkDBRec_eq_tr`) must not use native
evaluation either:
they may depend only on `propext`, `Classical.choice` and `Quot.sound`.

Every `@[csimp]` candidate of the project must be in `strictTheorems`, so a
compiler replacement rule cannot rest on native evaluation: every constant of
the form `@f = @g` (the only form Lean accepts for `@[csimp]`; Lean accepts it
on a theorem, an axiom, a definition, an `unsafe` definition or an `opaque`) and
every constant recorded in the `csimp` extension, global or scoped. The shape
test covers `local` attributes, which leave no trace in an importing module.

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
The rerun executes the same compiled checker as the command that recorded the
axiom: it adds evidence that the evaluation took place and returns `true`, and
the compiler stays in the trusted base. Any other native axiom fails the run, and so does
any native axiom of the second kind: the witness and exhaustive-search checks
of the applications use kernel evaluation (`decide`, `decide +kernel`), so
the project has no `native_decide` axiom. `scripts/AxiomsNeg.lean` checks
each decision function of this audit on positive and negative controls.

No project constant may carry `@[implemented_by]` other than constructor-index
functions `T.ctorIdx` of the form that Lean generates for inductive types (the
audit checks each against the generator's terms), and none may carry `@[extern]`
(the two attributes are tested independently).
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
proof-side `NormRefine.R`, except these three and their compiler-generated
auxiliaries. A reference to a closed term named after them (the compiler
shares closed terms such as `#[]` between definitions and names them after
the first user) counts only if the closed term itself calls one of them.

The audit scans the modules of the project, including the tests that the build
imports, but not the audit scripts themselves and not files outside the package:
`PBCatcher.AxiomAudit.isProjectModule` selects a module `m` by
``m.getRoot == `PBCatcher || m == `PBCatcherKernel``. Each check fails if it scans
no project module or no declaration.
-/
import PBCatcher
import AxiomAudit

set_option maxHeartbeats 0

open Lean PBCatcher.AxiomAudit

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isAllowed (ax : Name) : Bool :=
  allowed.contains ax || isNative ax

run_cmd do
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
  let mut theorems : Nat := 0
  let mut native : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  let mut nativeAxs : NameSet := {}
  let mut csimpThms : Array Name := #[]
  for c in consts do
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
  if theorems == 0 then
    throwError "no theorem in the project modules (the audit sees no data)"
  logInfo m!"axiom audit: {theorems} theorems, {native} nativeEqTrue uses, {bad.size} disallowed axioms"
  let mut strictBad : Array (Name × Name) := #[]
  for c in strictTheorems do
    for ax in ← collectAxioms c do
      unless allowed.contains ax do strictBad := strictBad.push (c, ax)
  logInfo m!"refinement audit: {strictTheorems.length} theorems, {strictBad.size} axioms outside propext, Classical.choice, Quot.sound"
  let csimpUnlistedAttr := csimpThms.filter (!strictTheorems.contains ·)
  logInfo m!"csimp audit: {csimpThms.size} project @[csimp] theorems, {csimpUnlistedAttr.size} not in the strict list"
  let (csimpCands, csimpUnlistedShape) := csimpUnlisted env (csimpRecorded env) consts
  logInfo m!"csimp shape audit: {mods.size} project modules, {consts.size} constants scanned, {csimpCands.size} of the form @f = @g or recorded as csimp, {csimpUnlistedShape.size} not in the strict list"
  let tally := tallyNative env nativeAxs.toList
  logInfo m!"native axiom audit: {nativeAxs.size} distinct native axioms, {tally.fast} about the fast checker, {tally.decide.size} native_decide checks that do not reach the checker, {tally.rejected.size} rejected"
  logInfo m!"native_decide audit: {tally.decide.size} native_decide axioms (0 allowed)"
  let mut fastAxs : Array (Name × Expr) := #[]
  for ax in nativeAxs.toList do
    match env.find? ax with
    | some (.axiomInfo i) =>
      if let .ok .fast := classifyNative env i.type then fastAxs := fastAxs.push (ax, i.type)
    | _ => pure ()
  let mut notTrue : Array Name := #[]
  for (ax, ty) in fastAxs do
    unless (← Elab.Command.liftTermElabM (reevaluates ty)) do notTrue := notTrue.push ax
  logInfo m!"re-evaluation audit: {fastAxs.size} native axioms re-evaluated, {fastAxs.size - notTrue.size} true, {notTrue.size} not true"
  let scan := scanNormalizer env
  logInfo m!"normalizer audit: {scan.fastUsers} compiled declarations call normalizeConstrFast, {scan.flagged.size} call the list normalizer or NormRefine.R"
  logInfo m!"normalizer declaration audit: {scan.modules} project modules, {scan.decls} compiled declarations scanned, {scan.exempt.size} exempt ({", ".intercalate (normalizerConsts.map toString)} and their auxiliaries), {scan.flagged.size} flagged"
  let mut genCtorIdx : Array Name := #[]
  let mut implBy : Array (Name × Name × String) := #[]
  let mut externs : Array Name := #[]
  for c in consts do
    for attr in nativeImplAttrs env c do
      match attr with
      | .implementedBy t =>
        match ← Elab.Command.liftTermElabM (ctorIdxPairDefect? c t) with
        | none => genCtorIdx := genCtorIdx.push c
        | some why => implBy := implBy.push (c, t, why)
      | .extern => externs := externs.push c
  logInfo m!"implemented_by/extern audit: {mods.size} project modules, {consts.size} constants scanned, {genCtorIdx.size} ctorIdx pairs of the generated form (each checked against the generator's terms), {implBy.size} other @[implemented_by], {externs.size} @[extern]"
  unless bad.isEmpty do
    throwError m!"disallowed axioms: {bad.toList}"
  unless strictBad.isEmpty do
    throwError m!"disallowed axioms in refinement theorems: {strictBad.toList}"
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
  if tally.fast == 0 then
    throwError "no native axiom about the fast checker found (audit sees no data)"
  unless notTrue.isEmpty do
    throwError m!"native axioms whose evaluation is not true when rerun: {notTrue.toList}"
  unless fastAxs.size == tally.fast do
    throwError m!"re-evaluation audit saw {fastAxs.size} fast-checker axioms, the tally {tally.fast}"
  unless scan.flagged.isEmpty do
    throwError m!"compiled code calls the list normalizer or NormRefine.R (import PBCatcher.NormalizeRefine before these definitions): {scan.flagged.toList}"
  if scan.decls == 0 then
    throwError "no compiled declaration in the project modules (normalizer audit sees no data)"
  if scan.fastUsers == 0 then
    throwError "no compiled declaration calls normalizeConstrFast (normalizer audit sees no data)"
  unless implBy.isEmpty && externs.isEmpty do
    throwError m!"project constants with @[implemented_by] other than a generated ctorIdx pair (constant, target, reason): {implBy.toList}; with @[extern]: {externs.toList}"
  if consts.isEmpty then
    throwError "no constant in the project modules (implemented_by/extern audit sees no data)"
