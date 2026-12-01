/-
Self-test of the native-axiom classifier of the axiom audit.

Run after `lake build`, with the precompiled checker library loaded (`.so` in
place of `.dylib` on Linux):

    lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib scripts/AxiomsNeg.lean

Declares forged and wrapped native axioms (negative controls) and genuine ones
(positive controls) and checks that `PBCatcher.AxiomAudit.classifyNative`,
the classifier that `scripts/Axioms.lean` applies to the project, rejects
every negative control and accepts every positive one with the expected kind.
Any mismatch fails the run with a nonzero exit code. Some controls evaluate
the verified checker in the interpreter on an empty proof, which is
rejected at once; nothing here is part of the project's theorems.

Further controls cover the other decision functions of the audit
(`scripts/AxiomAudit.lean`), each on a fixture declared here:

* C1, C2, C3: a global, a `local` and a `scoped` `@[csimp]` theorem outside
  `strictTheorems` are flagged by `csimpUnlisted`; C1 is also seen by
  `Compiler.hasCSimpAttribute`, while C2 is invisible to it once its section
  is closed and is caught by the shape test alone.
* C4, C5: an `unsafe def` of the form `@f = @g` and a `@[local csimp]
  unsafe def` inside a closed section are flagged by `csimpUnlisted` (the
  shape test covers every constant kind, not only theorems and axioms).
* D1: the `native_decide` theorem P1 is classified `.decide` by `tallyNative`
  and `NativeTally.failures` rejects it; the fast-checker theorem
  `ChromaticShowcase.petersen_chi` is accepted.
* S1, R1: compiled code that calls the list normalizer `normalizeConstr.go`
  or the proof-side `NormRefine.R` is flagged by `normalizerCallee?`; F1:
  compiled code that calls `normalizeConstr` here runs `normalizeConstrFast`
  (the `@[csimp]` rule fires in an importing module) and is not flagged.
* E1: a hand-written axiom with a native-axiom name, an allowed head and
  arity and a false evaluation (`Fast.checkOPBBoolFast "" "" = true`) is
  accepted by `classifyNative` as `.fast` and rejected by `reevaluates`;
  E2: an axiom recorded by `Lean.Meta.nativeEqTrue` while a `@[local csimp]`
  rule inside a section replaced `Fast.checkOPBBoolFast` by a constant-true
  function is rejected by `reevaluates` once the section is closed; E3: a
  native axiom of the project (`PaleyShowcase.paley13_no_is4`) re-evaluates
  to `true`.
* T1-T6 (every strict-list name and every `@[csimp]` candidate must be a
  theorem): T1 the forgery of `proflogs/review/g9/`, a `@[csimp] unsafe def`
  of the form `@f = @g` that refers to itself, T2 a definition, T3 an
  `opaque`, T4 an axiom, each passed as a strict-list name, are rejected by
  `strictDefects` and flagged by `csimpUnlisted` despite the name, and
  `kindFailures`, on which `scripts/Axioms.lean` fails, reports each of them
  as a strict-list name and as a `@[csimp]` candidate; T5 a theorem is
  accepted by all three; T6 every name of `strictTheorems` is a theorem, and
  `kindFailures` reports nothing for the project constants.
* M1-M3 (the root module, which `scripts/replay.sh` does not replay, must
  declare no constants): `importOnlyDefect?` accepts M1 the root `PBCatcher`
  and rejects M2 `PBCatcher.Reflect`, which declares constants, and M3 a
  module that is not imported.
* I3-I11 (initialization entries): `initEntryDefect?`, applied to every entry of
  this module (`currentInitEntries`), rejects each: I3 `@[init f]` on a
  definition, I4 an initializer of type `IO Unit`, I5 a `register_option`, I6 an
  `opaque` of type `Lean.Option Nat` initialized otherwise, I7 an `initialize` of
  an `IO.Ref`, I8a, I8b the `@[builtin_init]` and the `@[init]` entry of one
  constant, I9 an entry for a constant of another module; I10 the reader sees
  exactly these entries of this module. I3-I10 read this module's entries with
  `currentInitEntries`; the audit's reader of imported modules, `moduleInitEntries`,
  is covered by I11: the project modules store none, and the imported modules (the
  toolchain) store entries of each of the four kinds (`@[init]` and `@[builtin_init]`,
  each with a named initializer and of type `IO Unit`).
* O1-O10, A1, A2 (the origin of imported modules): `moduleOriginDefect?` rejects
  O1 a module of a package, O2 a package module named `Lean.Evil`, O3 a project
  module outside the project build, O4 another library root in the project
  build, O5 a project module in the toolchain directory, O6 a directory that only
  shares a prefix with the toolchain's, and accepts O7 a project module, O8 a
  toolchain module and O9 `AxiomAudit` in their directories (given paths);
  `importsAuditLibrary` flags A1 an import of `AxiomAudit` and not A2 other
  imports; O10 `moduleOriginDefects` accepts every module of this environment
  with the `.olean` file that the search path gives for it (the file that the
  import used, when run with `lake env lean`, without `--setup`) and counts at
  least one toolchain module.
* U1-U6, X2, X3, C6, C7, V1-V3: `unsafeRecDefect?` rejects U1 a hand-written
  `unsafe def f._unsafe_rec` beside a total `def f`, U2 a non-recursive
  `partial def f._unsafe_rec` (a safe definition), U4 the name without a base,
  U6 an `opaque f._unsafe_rec` beside a total `def f`, and accepts U3 the
  `_unsafe_rec` that Lean generates for a recursive `partial def` and U5 the
  project's; `nativeImplAttrs` reports X2 an `@[export]` and finds
  X3 none in the project; `csimpEntryDefect?` rejects C6 a `@[csimp]` entry of
  this module for a toolchain theorem and accepts C7 the entries of the project
  modules; `projectAxiomDefect?` rejects V1 an unused axiom that is not a native
  axiom; `defAxiomDefects` reports V2 `sorryAx` in a definition and V3 nothing in
  the project's definitions and opaque constants.
* W1 (axiom lists stored in `.olean` files): every stored axiom list of every
  project module is emptied in this file's environment, as meta code of a module
  could do before its `.olean` is written; `axiomsOfInfo`, which the audit uses,
  must return the same lists as before for every project theorem copy, and
  `collectAxioms` must lose axioms for at least one (data control).
* W2 (copies of one name): a copy of the theorem `PaleyShowcase.paley13_no_is4`
  with the value `sorryAx`, as a second module could store under the same name and
  type; `axiomsOfInfo` must report `sorryAx` for the copy, while `axiomsOf` on the
  name (the copy that `Environment.find?` returns) does not (data control).
* W3 (cycles): the inductive type `CycBad`, whose constructor type uses `sorry`,
  and the mutual pair `CycM1`, `CycM2`: `axiomsOf` with one shared cache, queried
  in both orders (constructor first, type first), must equal a traversal without
  a cache for every member.
* I1: the `@[implemented_by]` fixture `innocent` is flagged by
  `nativeImplAttrs`, and the module filter `isProjectModule` excludes this
  script and the audit library.
* K (the rule `ctorIdxPairDefect?` for constructor-index functions of the
  form Lean generates), each control with its expected reason, for every
  rejection case: N1 a hand-written `T.ctorIdx` (a `match`, the same
  function as the generator's term); N2 a type that is not inductive; N3
  another `_impl` name; N4 a one-constructor type with the generator's terms;
  N5 an `_impl` returning 0; N6, N7 a generated pair with `@[extern]` on
  `T.ctorIdx` or on `_impl`; N8 `@[export]` on `_impl`; N9 level
  parameters swapped on `T.ctorIdx` only (N9 and N17 each fail one conjunct
  of the level-parameter check); N10 `T.ctorIdx` opaque; N11 `T.ctorIdx`
  unsafe; N12 `_impl` opaque; N13 `_impl` safe; N14 `_impl` of another (defeq) type; N15 a
  `T.ctorIdx` type other than the generator's; N16 a proposition; N17 level
  parameters swapped on `_impl` only; N18 `@[export]` on `T.ctorIdx`; N19 an
  inductive type added by `addDecl` without `casesOn`; N20 the same with a
  definition `T.casesOn` that has no extra universe level (an elaborated
  inductive type in `Type` always has a large `casesOn`); B1 a
  runtime builtin type (`Nat`); I2 the fixture `innocent` (reason compared
  exactly, so that it is the first name check and not the `_impl` name
  check). Accepted: P1 a pair built with the generator's terms, and generated pairs G1
  (`Sat.PB.Literal`), G2 (`Option`), G3 (universe-polymorphic, with an
  index), G4, G5 (mutual), G6 (nested), G7 (no constructor). X1:
  `nativeImplAttrs` reports `@[extern]` beside `@[implemented_by]`.
-/
import PBCatcher
import AxiomAudit

open Lean PBCatcher.AxiomAudit PBCatcher.Reflect

namespace AxiomsNeg

-- N1: an axiom named like a native axiom, with a type of another form.
axiom «_native».fake.ax_1 : False

-- Wrappers of the checker entry points under other names.
def wrappedCheck := @checkProofBool
def wrappedClaim := @proofClaim?
def wrappedClaimBool := @checkProofClaimBool
def wrappedCheckNot (c : Array Constr) (n : Nat) (o : Objective)
    (names : List (String × Nat)) (s : String) : Bool :=
  !checkProofBool c n o names s

-- A function whose logical body is `false` but whose compiled code runs the
-- checker through `@[implemented_by]`.
def innocentImpl (_ : Unit) : Bool := !checkProofBool #[] 0 [] [] ""
@[implemented_by innocentImpl] def innocent (_ : Unit) : Bool := true

-- N2: `nativeEqTrue`-style axiom about a wrapper of `checkProofBool`.
axiom «_native».wrap.ax_1 : wrappedCheck #[] 0 [] [] "" = true

-- N3: a real `nativeEqTrue` axiom about a wrapper (not the fast checker,
-- not a `decide` term).
run_meta do
  let e := mkAppN (mkConst ``wrappedCheckNot)
    #[← Meta.mkAppM ``List.toArray #[← Meta.mkListLit (mkConst ``Constr) []],
      mkNatLit 0, ← Meta.mkListLit (← Meta.mkAppM ``Prod #[mkConst ``Nat, mkConst ``Sat.PB.Literal]) [],
      ← Meta.mkListLit (← Meta.mkAppM ``Prod #[mkConst ``String, mkConst ``Nat]) [],
      mkStrLit ""]
  match ← Meta.nativeEqTrue `axioms_neg e with
  | .success ax =>
    let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
    addDecl <| .thmDecl {
      name := `AxiomsNeg.n3
      levelParams := []
      type := type
      value := ax }
  | .notTrue => throwError "control n3: evaluation returned false"

-- N4-N9: `native_decide` on terms that reach a checker constant (N9: the
-- entry point on the OPB text).
theorem n4 : wrappedCheck #[] 0 [] [] "" = false := by native_decide
theorem n5 : (wrappedClaim #[] 0 [] 0 [] "").isNone = true := by native_decide
theorem n6 : wrappedClaimBool #[] 0 [] 0 [] "" .unsat = false := by native_decide
theorem n7 : innocent () = true := by native_decide
theorem n8 : Fast.checkProofBoolFast #[] 0 [] [] "" = false := by native_decide
theorem n9 : Fast.checkOPBBoolFast "" "" = false := by native_decide

-- N10: `nativeEqTrue` axiom about a wrapper of the text entry point.
def wrappedOPBNot (opb proof : String) : Bool := !Fast.checkOPBBoolFast opb proof
run_meta do
  let e := mkApp2 (mkConst ``wrappedOPBNot) (mkStrLit "") (mkStrLit "")
  match ← Meta.nativeEqTrue `axioms_neg e with
  | .success ax =>
    let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
    addDecl <| .thmDecl {
      name := `AxiomsNeg.n10
      levelParams := []
      type := type
      value := ax }
  | .notTrue => throwError "control n10: evaluation returned false"

-- P1: an ordinary `native_decide` check.
theorem p1 : (2 : Nat) + 2 = 4 := by native_decide

-- P2, P3: `native_decide` on witness checks of the applications, whose
-- definition bodies the classifier walks without reaching a checker. The
-- project's own witness checks use kernel evaluation (`decide`).
theorem p2 : IndependentSet.checkIndependent (IndependentSet.paley 13)
    (fun | 0 | 2 | 8 => true | _ => false) = true := by native_decide
theorem p3 : Schur.checkSchurFree 4 (fun | 1 | 4 => true | _ => false) = true := by
  native_decide

/-- What a control's native axioms must classify as: `none` = rejected. -/
def controls : List (Name × Option NativeKind) :=
  [(``«_native».fake.ax_1, none),
   (``«_native».wrap.ax_1, none),
   (``n3, none),
   (``n4, none),
   (``n5, none),
   (``n6, none),
   (``n7, none),
   (``n8, none),
   (``n9, none),
   (``n10, none),
   (``p1, some .decide),
   (``p2, some .decide),
   (``p3, some .decide),
   (``PaleyShowcase.paley13_no_is4, some .fast),
   (``ChromaticShowcase.petersen_chi, some .fast),
   (``PBCatcher.Tests.Reflect.php21_reflect, some .fast),
   (``PBCatcher.Tests.Reflect.solution_logging_max_objective_reflect, some .fast),
   (``PBCatcher.Tests.Reflect.vc6_bounds_array, some .fast)]

run_meta do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  let mut checked := 0
  let mut lines : Array MessageData := #[]
  for (c, expected) in controls do
    let axs ← nativeAxiomsOf c
    if axs.isEmpty then
      failures := failures.push m!"{c}: no native axiom"
    for ax in axs do
      checked := checked + 1
      let some (.axiomInfo info) := env.find? ax
        | failures := failures.push m!"{c}: axiom {ax} not found"
      let verdict := classifyNative env info.type
      lines := lines.push <| match verdict with
        | .ok k => m!"{c}: accepted as {repr k}"
        | .error r => m!"{c}: rejected: {r}"
      match verdict, expected with
      | .error _, none => pure ()
      | .ok k, some k' => unless k == k' do
          failures := failures.push m!"{c}: {ax} classified {repr k}, expected {repr k'}"
      | .ok k, none =>
          failures := failures.push m!"{c}: {ax} accepted as {repr k}, expected rejected"
      | .error r, some k' =>
          failures := failures.push m!"{c}: {ax} rejected ({r}), expected {repr k'}"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"axiom audit self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"axiom audit self-test: {controls.length} controls, {checked} native axioms, all classified as expected"

-- C1: a compiler replacement rule outside the strict list of the audit.
def slowId (n : Nat) : Nat := n + 0
def fastId (n : Nat) : Nat := n
@[csimp] theorem slowId_eq_fastId : @slowId = @fastId := by
  funext n
  rfl

-- C2: the same with a `local` attribute; the entry disappears with the section.
section
def slowIdL (n : Nat) : Nat := n + 0
def fastIdL (n : Nat) : Nat := n
@[local csimp] theorem slowIdL_eq_fastIdL : @slowIdL = @fastIdL := by
  funext n
  rfl
end

-- C3: the same with a `scoped` attribute.
namespace ScopedCSimp
def slowIdS (n : Nat) : Nat := n + 0
def fastIdS (n : Nat) : Nat := n
@[scoped csimp] theorem slowIdS_eq_fastIdS : @slowIdS = @fastIdS := by
  funext n
  rfl
end ScopedCSimp

-- C4: an `unsafe def` of the form `@f = @g` (Lean accepts `@[csimp]` on it).
def slowIdU (n : Nat) : Nat := n + 0
def fastIdU (n : Nat) : Nat := n
unsafe def slowIdU_eq_fastIdU : @slowIdU = @fastIdU := unsafeCast ()

-- C5: a `local` `@[csimp]` attribute on an `unsafe def`; the entry
-- disappears with the section.
section
def slowIdLU (n : Nat) : Nat := n + 0
def fastIdLU (n : Nat) : Nat := n
@[local csimp] unsafe def slowIdLU_eq_fastIdLU : @slowIdLU = @fastIdLU := unsafeCast ()
end

-- E1: a hand-written axiom with the name shape of `nativeEqTrue`, an allowed
-- head and arity, and a false statement (n9 proves `= false`).
axiom «_native».forgeFast.ax_1 : Fast.checkOPBBoolFast "" "" = true

-- E2: a genuine `nativeEqTrue` axiom recorded while a local rule replaces the
-- fast checker by a constant-true function; the rule ends with the section.
def alwaysTrue (_ _ : String) : Bool := true
section
@[local csimp] unsafe def fastIsTrue : @Fast.checkOPBBoolFast = @alwaysTrue := unsafeCast ()
run_meta do
  let e := mkApp2 (mkConst ``Fast.checkOPBBoolFast) (mkStrLit "") (mkStrLit "")
  match ← Meta.nativeEqTrue `axioms_neg e with
  | .success ax =>
    let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
    addDecl <| .thmDecl {
      name := `AxiomsNeg.e2
      levelParams := []
      type := type
      value := ax }
  | .notTrue => throwError "control e2: evaluation returned false"
end

-- S1: compiled code that calls the list normalizer (no `@[csimp]` rule
-- replaces `normalizeConstr.go`).
def slowNormUser (c : Constr) : Constr :=
  PBCatcher.normalizeConstr.go (2 * c.terms.length + 1) c.terms c.degree

-- R1: compiled code that calls the proof-side `NormRefine.R`.
def rNormUser (c : Constr) : Constr := PBCatcher.NormRefine.R c.terms c.degree

-- F1: compiled code that calls `normalizeConstr` in a module that imports
-- `PBCatcher.NormalizeRefine`.
def fastNormUser (c : Constr) : Constr := PBCatcher.normalizeConstr c

run_meta do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  let mut lines : Array MessageData := #[]
  let mut controls : Nat := 0
  -- C1-C5
  unless Compiler.hasCSimpAttribute env ``slowId_eq_fastId do
    failures := failures.push m!"C1: @[csimp] theorem not detected by hasCSimpAttribute"
  lines := lines.push m!"C2: hasCSimpAttribute after the section: {Compiler.hasCSimpAttribute env ``slowIdL_eq_fastIdL}"
  if Compiler.hasCSimpAttribute env ``slowIdL_eq_fastIdL then
    failures := failures.push m!"C2: hasCSimpAttribute sees the local rule after its section (the shape test is then not the only guard, as the control assumes)"
  let recorded := csimpRecorded env
  for (code, c, flag) in [("C1", ``slowId_eq_fastId, true), ("C2", ``slowIdL_eq_fastIdL, true),
      ("C3", ``ScopedCSimp.slowIdS_eq_fastIdS, true), ("C4", ``slowIdU_eq_fastIdU, true),
      ("C5", ``slowIdLU_eq_fastIdLU, true)] do
    controls := controls + 1
    let (cands, unlisted) := csimpUnlisted env recorded #[c]
    lines := lines.push m!"{code}: candidate {cands.contains c}, flagged {unlisted.contains c}"
    unless unlisted.contains c == flag do
      failures := failures.push m!"{code}: csimpUnlisted flags {c}: {unlisted.contains c}, expected {flag}"
  unless recorded.contains ``ScopedCSimp.slowIdS_eq_fastIdS do
    failures := failures.push m!"C3: scoped @[csimp] entry not recorded by csimpRecorded"
  -- D1
  controls := controls + 1
  let decideTally := tallyNative env (← nativeAxiomsOf ``p1).toList
  lines := lines.push m!"D1: p1 tally: {decideTally.decide.size} native_decide, failures {decideTally.failures.toList}"
  unless decideTally.decide.size == 1 && !decideTally.failures.isEmpty do
    failures := failures.push m!"D1: native_decide theorem p1 not rejected as native_decide"
  let fastTally := tallyNative env (← nativeAxiomsOf ``ChromaticShowcase.petersen_chi).toList
  unless fastTally.fast.size ≥ 1 && fastTally.failures.isEmpty do
    failures := failures.push m!"D1: fast-checker theorem petersen_chi not accepted: {fastTally.failures.toList}"
  -- S1, R1, F1
  for (code, c, flag) in [("S1", ``slowNormUser, true), ("R1", ``rNormUser, true),
      ("F1", ``fastNormUser, false)] do
    controls := controls + 1
    match IR.findEnvDecl env c with
    | some d =>
      let callee := normalizerCallee? env d
      lines := lines.push m!"{code}: {c} calls {callee}"
      unless callee.isSome == flag do
        failures := failures.push m!"{code}: normalizerCallee? {c} = {callee}, expected flagged = {flag}"
      if code == "F1" then
        unless (IR.collectUsedDecls env [d]).contains fastNormalizer do
          failures := failures.push m!"F1: compiled code does not call normalizeConstrFast"
    | none => failures := failures.push m!"{code}: no IR for {c}"
  -- I1
  controls := controls + 1
  let attr := nativeImplAttrs env ``innocent
  lines := lines.push m!"I1: innocent has {repr attr}"
  unless attr == #[.implementedBy ``innocentImpl] do
    failures := failures.push m!"I1: @[implemented_by] fixture not flagged by nativeImplAttrs"
  unless (nativeImplAttrs env ``innocentImpl).isEmpty do
    failures := failures.push m!"I1: plain definition innocentImpl flagged by nativeImplAttrs"
  let mainMod ← getMainModule
  let mods := (projectModules env).map (·.1)
  if isProjectModule mainMod || isProjectModule `AxiomAudit || mods.contains `AxiomAudit ||
      mods.contains mainMod || !mods.contains `PBCatcher.Reflect then
    failures := failures.push m!"I1: module filter wrong (main module {mainMod}, project modules {mods})"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"csimp, native_decide, normalizer and implemented_by self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"csimp, native_decide, normalizer and implemented_by self-test: {controls} controls as expected"

-- E1-E3
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  let mut lines : Array MessageData := #[]
  let mut checked : Nat := 0
  let mut forged : Nat := 0
  let mut genuine : Nat := 0
  let eControls : List (String × Name × Bool) := [("E1", ``«_native».forgeFast.ax_1, false),
    ("E2", ``e2, false), ("E3", ``PaleyShowcase.paley13_no_is4, true)]
  for (code, c, expect) in eControls do
    let axs ← nativeAxiomsOf c
    if axs.isEmpty then
      failures := failures.push m!"{code}: no native axiom in {c}"
    for ax in axs do
      checked := checked + 1
      let some (.axiomInfo i) := env.find? ax
        | failures := failures.push m!"{code}: axiom {ax} not found"
      let kind := classifyNative env i.type
      let r ← reevaluates i.type
      lines := lines.push m!"{code}: {ax}: classified {match kind with | .ok k => s!"{repr k}" | .error e => s!"rejected ({e})"}, re-evaluates to {r}"
      unless (match kind with | .ok .fast => true | _ => false) do
        failures := failures.push m!"{code}: {ax} not classified .fast"
      if r == expect then
        if expect then genuine := genuine + 1 else forged := forged + 1
      else
        failures := failures.push m!"{code}: {ax} re-evaluates to {r}, expected {expect}"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"re-evaluation self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"re-evaluation self-test: {eControls.length} controls, {checked} native axioms, {forged} forged rejected and {genuine} genuine accepted as expected"

/-! ### I3-I11: initialization entries; O, A: the origin of imported modules -/

-- I3: `@[init]` on a definition whose body is `false`; compiled code in an importing
-- module reads `true` (`proflogs/review/g9/scratch_R/r2/`).
def i3InitFn : IO Bool := pure true
@[init i3InitFn] def i3Flag : Bool := false

-- I4: an initializer of type `IO Unit`.
@[init] def i4Init : IO Unit := pure ()

-- I5: a `register_option` (an `@[init]` entry of an `opaque` of type `Lean.Option Nat`).
register_option axiomsNeg.i5Option : Nat := { defValue := 1, descr := "self-test" }

-- I6: an `opaque` of type `Lean.Option Nat` with another initialization function.
initialize i6Option : Lean.Option Nat ← pure { name := `axiomsNeg.i6, defValue := 0 }

-- I7: an `opaque` of another type (an `IO.Ref`).
initialize i7Ref : IO.Ref Nat ← IO.mkRef 0

-- I8: both attributes on one constant, `@[builtin_init]` and `@[init]`, as in
-- `proflogs/review/g9/scratch_A2/A2Dual.lean`.
def i8RegFn : IO (Lean.Option Nat) :=
  Lean.Option.register `axiomsNeg.i8 { defValue := 1, descr := "self-test" }
def i8EvilFn : IO (Lean.Option Nat) := pure { name := `axiomsNeg.i8, defValue := 42 }
@[builtin_init i8RegFn, init i8EvilFn] opaque i8Dual : Lean.Option Nat

-- I9: an `@[init]` entry for a constant of another module (a definition of
-- `AxiomAudit`), added to the extension directly, as in
-- `proflogs/review/g9/scratch_A2/A2Foreign.lean`.
run_meta modifyEnv fun env =>
  regularInitAttr.ext.addEntry env (``PBCatcher.AxiomAudit.missingNames, ``i3InitFn)

run_meta do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  let mut lines : Array MessageData := #[]
  let mut rejected : Nat := 0
  let mut accepted : Nat := 0
  -- I3-I9: every entry of this module (`currentInitEntries`) is seen once and rejected
  -- by `initEntryDefect?`, as `scripts/Axioms.lean` decides the entries of a project
  -- module (the expected reason; the function is given where a constant has two entries)
  let entries := currentInitEntries env
  let initControls : List (String × Name × Option Name × String) :=
    [("I3", ``i3Flag, some ``i3InitFn, "@[init] entry"),
     ("I4", ``i4Init, some .anonymous, "IO Unit"),
     ("I5", ``axiomsNeg.i5Option, none, "@[init] entry"),
     ("I6", ``i6Option, none, "@[init] entry"),
     ("I7", ``i7Ref, none, "@[init] entry"),
     ("I8a", ``i8Dual, some ``i8RegFn, "@[builtin_init] entry"),
     ("I8b", ``i8Dual, some ``i8EvilFn, "@[init] entry"),
     ("I9", ``PBCatcher.AxiomAudit.missingNames, some ``i3InitFn, "@[init] entry")]
  for (code, c, expectFn, expect) in initControls do
    let matching := entries.filter fun (d, fn, _) => d == c && expectFn.all (· == fn)
    let some (_, fn, builtin) := matching[0]?
      | failures := failures.push m!"{code}: no @[init]/@[builtin_init] entry for {c} {expectFn}"
    unless matching.size == 1 do
      failures := failures.push m!"{code}: {matching.size} entries for {c} {expectFn}, expected 1"
    let r := initEntryDefect? c fn builtin
    lines := lines.push m!"{code}: entry ({c}, {fn}, builtin {builtin}): {r.getD "accepted"}"
    match r with
    | some why =>
      if (why.splitOn expect).length > 1 then rejected := rejected + 1
      else failures := failures.push m!"{code}: rejected for '{why}', expected a reason containing '{expect}'"
    | none => failures := failures.push m!"{code}: initEntryDefect? accepts the entry, expected rejected"
  -- I10 (data control): the reader sees exactly the entries of this module that the
  -- controls name, so it sees entries at all
  lines := lines.push m!"I10: this module stores {entries.size} entries, the controls name {initControls.length}"
  if entries.size == initControls.length then accepted := accepted + 1
  else failures := failures.push m!"I10: this module stores {entries.size} entries, the controls name {initControls.length}: {entries.toList}"
  -- I11: the project modules store no entry, while the imported modules as a whole
  -- (the toolchain) store entries of each of the four kinds (regular and builtin, each
  -- with a named initializer and of type `IO Unit`), so the reader sees each kind
  let mut projEntries : Array (Name × Name × Bool) := #[]
  for (_, idx) in projectModules env do
    projEntries := projEntries ++ moduleInitEntries env idx
  let mut kinds : Array Nat := #[0, 0, 0, 0]
  for idx in [0:env.header.moduleNames.size] do
    for (_, fn, builtin) in moduleInitEntries env idx do
      let k := (if builtin then 2 else 0) + (if fn.isAnonymous then 1 else 0)
      kinds := kinds.modify k (· + 1)
  let kindsMsg := m!"regular named {kinds[0]!}, regular IO Unit {kinds[1]!}, builtin named {kinds[2]!}, builtin IO Unit {kinds[3]!}"
  lines := lines.push m!"I11: project entries {projEntries.toList}; entries in all imported modules: {kindsMsg}"
  if projEntries.isEmpty && kinds.all (· > 0) then accepted := accepted + 1
  else failures := failures.push m!"I11: project entries {projEntries.toList}, imported entries: {kindsMsg}"
  -- O1-O9: `moduleOriginDefect?` on given paths (`/w` the project, `/t` the toolchain)
  let projLib : System.FilePath := "/w/.lake/build/lib/lean"
  let tcLib : System.FilePath := "/t/lib/lean"
  let controls : List (String × Name × System.FilePath × Bool) :=
    [("O1", `R1Evil, "/w/.lake/packages/evil/.lake/build/lib/lean/R1Evil.olean", true),
     ("O2", `Lean.Evil, "/w/.lake/packages/evil/.lake/build/lib/lean/Lean/Evil.olean", true),
     ("O3", `PBCatcher.R1Host, "/x/lib/PBCatcher/R1Host.olean", true),
     ("O4", `Evil, "/w/.lake/build/lib/lean/Evil.olean", true),
     ("O5", `PBCatcher.Reflect, "/t/lib/lean/PBCatcher/Reflect.olean", true),
     ("O6", `Evil, "/t/lib/lean2/Evil.olean", true),
     ("O7", `PBCatcher.Reflect, "/w/.lake/build/lib/lean/PBCatcher/Reflect.olean", false),
     ("O8", `Init.Prelude, "/t/lib/lean/Init/Prelude.olean", false),
     ("O9", `AxiomAudit, "/w/.lake/build/lib/lean/AxiomAudit.olean", false)]
  for (code, m, olean, expectReject) in controls do
    let r := moduleOriginDefect? m olean projLib tcLib
    lines := lines.push m!"{code}: {m} from {olean}: {r.getD "accepted"}"
    match r, expectReject with
    | some _, true => rejected := rejected + 1
    | none, false => accepted := accepted + 1
    | _, _ => failures := failures.push m!"{code}: moduleOriginDefect? {m} {olean} = {r}, expected rejected = {expectReject}"
  -- A1: a project module that imports the audit library
  let a1 := importsAuditLibrary #[{ module := `Init }, { module := `AxiomAudit }]
  let a2 := importsAuditLibrary #[{ module := `Init }, { module := `PBCatcher.Reflect }]
  lines := lines.push m!"A1: imports with AxiomAudit flagged {a1}; A2: imports without it flagged {a2}"
  if a1 then rejected := rejected + 1
  else failures := failures.push m!"A1: importsAuditLibrary does not flag an import of AxiomAudit"
  if !a2 then accepted := accepted + 1
  else failures := failures.push m!"A2: importsAuditLibrary flags imports without AxiomAudit"
  -- O10: every module of this environment, with the `.olean` file that the search path
  -- gives for it (the file that the import used, when run with `lake env lean`, without
  -- `--setup`), and at least one module accepted as a toolchain module
  let (checked, toolchain, bad) ←
    moduleOriginDefects env ".lake/build/lib/lean" (← getLibDir (← getBuildDir))
  lines := lines.push m!"O10: {checked} imported modules checked, {toolchain} toolchain modules, defects {bad.toList}"
  if bad.isEmpty && toolchain > 0 then accepted := accepted + 1
  else failures := failures.push m!"O10: {checked} modules checked, {toolchain} toolchain modules, defects {bad.toList}"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"init and module origin self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"init and module origin self-test: {rejected + accepted} controls as expected ({rejected} rejected, {accepted} accepted)"

/-! ### U, X2, C6, V: `_unsafe_rec` names, `@[export]`, `@[csimp]` entries for foreign
theorems, axioms of axioms and definitions -/

-- U1: a hand-written `unsafe def f._unsafe_rec` beside a total `def f`; compiled code of
-- `f` runs it (`proflogs/review/g9/scratch_R4/A1.out`).
def u1F : Unit → Bool := fun _ => false
unsafe def u1F._unsafe_rec : Unit → Bool := fun _ => true

-- U2: a non-recursive `partial def` under the name, which Lean adds as a safe definition.
def u2F : Unit → Bool := fun _ => false
partial def u2F._unsafe_rec : Unit → Bool := fun _ => true

-- U3: a recursive `partial def`; Lean generates `u3Loop._unsafe_rec` (accepted).
partial def u3Loop (n : Nat) : Nat := if n == 0 then 0 else u3Loop (n - 1)

-- U4: the name without a base constant.
unsafe def u4NoBase._unsafe_rec : Nat := 0

-- U6: an `opaque` under the name beside a total `def f` (kind other than a definition).
def u6F : Unit → Bool := fun _ => false
opaque u6F._unsafe_rec : Unit → Bool

-- X2: an exported definition that is not part of a constructor-index pair.
@[export lean_axiomsneg_x2] def x2Exported (n : Nat) : Nat := n

-- C6: `@[csimp]` on a theorem of a toolchain module, stored by this module.
attribute [csimp] List.MergeSort.Internal.mergeSort_eq_mergeSortTR

-- V1: a project axiom that no theorem uses; V2: a definition that depends on `sorryAx`.
axiom v1UnusedBad : False
def v2Bogus : Nat := sorry

run_meta do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  let mut lines : Array MessageData := #[]
  let mut rejected : Nat := 0
  let mut accepted : Nat := 0
  let mut projConsts : Array Name := #[]
  for (_, idx) in projectModules env do
    projConsts := projConsts ++ env.header.moduleData[idx]!.constNames
  -- U1-U4, U6: `unsafeRecDefect?`, with the exact message
  let uControls : List (String × Name × Option String) :=
    [("U1", ``u1F._unsafe_rec,
        some s!"`{``u1F._unsafe_rec}` has kind unsafe def, not a partial definition"),
     ("U2", ``u2F._unsafe_rec,
        some s!"`{``u2F._unsafe_rec}` has kind def, not a partial definition"),
     ("U3", `AxiomsNeg.u3Loop._unsafe_rec, none),
     ("U4", ``u4NoBase._unsafe_rec,
        some s!"{``u4NoBase._unsafe_rec} has no base constant {`AxiomsNeg.u4NoBase}"),
     ("U6", ``u6F._unsafe_rec,
        some s!"`{``u6F._unsafe_rec}` has kind opaque, not a partial definition")]
  for (code, c, expect) in uControls do
    let r := unsafeRecDefect? env c
    lines := lines.push m!"{code}: {c}: {r.getD "accepted"}"
    match expect, r with
    | none, none => accepted := accepted + 1
    | some s, some why =>
      if why == s then rejected := rejected + 1
      else failures := failures.push m!"{code}: rejected for '{why}', expected '{s}'"
    | _, _ => failures := failures.push m!"{code}: unsafeRecDefect? = {r}, expected {expect}"
  -- U5: the project's constants named `f._unsafe_rec` are accepted (and there are some)
  let projRecs := projConsts.filter (Compiler.isUnsafeRecName? · |>.isSome)
  let projRecBad := projRecs.filterMap (unsafeRecDefect? env ·)
  lines := lines.push m!"U5: {projRecs.size} project constants named f._unsafe_rec, rejected {projRecBad.toList}"
  if projRecBad.isEmpty && projRecs.size > 0 then accepted := accepted + 1
  else failures := failures.push m!"U5: {projRecs.size} project _unsafe_rec constants, rejected {projRecBad.toList}"
  -- X2: `nativeImplAttrs` reports `@[export]`; X3: no project constant has one
  let x2 := nativeImplAttrs env ``x2Exported
  lines := lines.push m!"X2: x2Exported has {repr x2}"
  if x2 == #[.export `lean_axiomsneg_x2] then rejected := rejected + 1
  else failures := failures.push m!"X2: nativeImplAttrs x2Exported = {repr x2}, expected the export"
  let projExports := projConsts.filter fun c =>
    (nativeImplAttrs env c).any fun | .export _ => true | _ => false
  lines := lines.push m!"X3: project constants with @[export]: {projExports.toList}"
  if projExports.isEmpty then accepted := accepted + 1
  else failures := failures.push m!"X3: project constants with @[export]: {projExports.toList}"
  -- C6: the entry of this module for the toolchain theorem is rejected; C7: the entries of
  -- the project modules are all in the strict list (and there are some)
  let thm := ``List.MergeSort.Internal.mergeSort_eq_mergeSortTR
  let here := currentCSimpEntries env
  let c6 := if here.contains thm then csimpEntryDefect? thm else some "no entry"
  lines := lines.push m!"C6: entry for {thm} stored by this module: {c6.getD "accepted"}"
  if here.contains thm && c6.isSome then rejected := rejected + 1
  else failures := failures.push m!"C6: entry for {thm}: present {here.contains thm}, defect {c6}"
  let mut projEntries : Array Name := #[]
  for (_, idx) in projectModules env do projEntries := projEntries ++ moduleCSimpEntries env idx
  let projEntryBad := projEntries.filterMap (csimpEntryDefect? ·)
  lines := lines.push m!"C7: {projEntries.size} @[csimp] entries of project modules, rejected {projEntryBad.toList}"
  if projEntryBad.isEmpty && projEntries.size > 0 then accepted := accepted + 1
  else failures := failures.push m!"C7: {projEntries.size} entries, rejected {projEntryBad.toList}"
  -- V1: `projectAxiomDefect?`; V2: `defAxiomDefects`; V3: the project's definitions
  let v1 := projectAxiomDefect? ``v1UnusedBad
  lines := lines.push m!"V1: {``v1UnusedBad}: {v1.getD "accepted"}"
  if v1.isSome then rejected := rejected + 1
  else failures := failures.push m!"V1: unused non-native axiom accepted"
  let (v2Bad, _, _) ← (defAxiomDefects #[← getConstInfo ``v2Bogus] isAllowedAxiom).run' {}
  lines := lines.push m!"V2: v2Bogus: disallowed axioms {v2Bad.toList}"
  if v2Bad.any (·.2 == ``sorryAx) then rejected := rejected + 1
  else failures := failures.push m!"V2: defAxiomDefects does not report sorryAx for v2Bogus: {v2Bad.toList}"
  let (v3Bad, v3Natives, v3Scanned) ← (defAxiomDefects (projectCopies env) isAllowedAxiom).run' {}
  lines := lines.push m!"V3: {v3Scanned} project definitions and opaque constants scanned: disallowed axioms {v3Bad.toList}, native axioms {v3Natives.size}"
  if v3Bad.isEmpty && v3Scanned > 0 then accepted := accepted + 1
  else failures := failures.push m!"V3: project definitions with disallowed axioms: {v3Bad.toList}"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"_unsafe_rec, export, csimp entry and axiom scan self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"_unsafe_rec, export, csimp entry and axiom scan self-test: {rejected + accepted} controls as expected ({rejected} rejected, {accepted} accepted)"

/-! ### T: non-theorems under a strict-list name or of the `@[csimp]` form

The fixtures stand in for strict-list names (passed to `strictDefects` and `csimpUnlisted`
as the list), since the real names are taken by the imported theorems. -/

-- T1: the forgery of `proflogs/review/g9/`: a global `@[csimp] unsafe def` of the form
-- `@f = @g` whose value refers to itself, so `collectAxioms` finds no axiom in it.
def g9F (_ : Unit) : Bool := false
def g9G (_ : Unit) : Bool := true
set_option linter.defProp false in
@[csimp] unsafe def g9Forged : @g9F = @g9G := g9Forged

-- T2-T5: a definition, an `opaque`, an axiom and (positive control) a theorem of the
-- form `@f = @g`.
def slowIdT (n : Nat) : Nat := n + 0
def fastIdT (n : Nat) : Nat := n
set_option linter.defProp false in
def defRuleT : @slowIdT = @fastIdT := funext fun _ => rfl
opaque opaqueRuleT : @slowIdT = @fastIdT := funext fun _ => rfl
axiom axiomRuleT : @slowIdT = @fastIdT
theorem thmRuleT : @slowIdT = @fastIdT := funext fun _ => rfl

run_meta do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  let mut lines : Array MessageData := #[]
  unless Compiler.hasCSimpAttribute env ``g9Forged do
    failures := failures.push m!"T1: fixture g9Forged is not a recorded @[csimp] rule"
  let listed := [``g9Forged, ``defRuleT, ``opaqueRuleT, ``axiomRuleT, ``thmRuleT]
  let defects := strictDefects env listed
  let recorded := csimpRecorded env
  let controls : List (String × Name × Option String) :=
    [("T1", ``g9Forged, some "unsafe def"), ("T2", ``defRuleT, some "def"),
     ("T3", ``opaqueRuleT, some "opaque"), ("T4", ``axiomRuleT, some "axiom"),
     ("T5", ``thmRuleT, none)]
  let mut rejected : Nat := 0
  let mut accepted : Nat := 0
  for (code, c, expect) in controls do
    let kind := (defects.find? (·.1 == c)).map (·.2)
    let (cands, flagged) := csimpUnlisted env recorded #[c] (strict := listed)
    -- the failure decision of `scripts/Axioms.lean`, on `c` as a strict-list name
    -- and on `c` as a `@[csimp]` candidate
    let asStrict := kindFailures env recorded #[] (strict := [c])
    let asCSimp := kindFailures env recorded #[c] (strict := [])
    lines := lines.push m!"{code}: {c}: strict list {kind.getD "accepted (theorem)"}, csimp candidate {cands.contains c}, csimp flagged {flagged.contains c}, kindFailures {asStrict.toList ++ asCSimp.toList}"
    unless kind == expect do
      failures := failures.push m!"{code}: strictDefects reports {kind} for {c}, expected {expect}"
    unless cands.contains c do
      failures := failures.push m!"{code}: {c} is not a @[csimp] candidate"
    unless flagged.contains c == expect.isSome do
      failures := failures.push m!"{code}: csimpUnlisted flags {c}: {flagged.contains c}, expected {expect.isSome}"
    unless asStrict.isEmpty == expect.isNone && asCSimp.isEmpty == expect.isNone do
      failures := failures.push m!"{code}: kindFailures reports {asStrict.size} (strict list) and {asCSimp.size} (@[csimp]) failures for {c}, expected {if expect.isSome then "1 and 1" else "0 and 0"}"
    if kind.isSome && flagged.contains c && !asStrict.isEmpty && !asCSimp.isEmpty then
      rejected := rejected + 1
    if kind.isNone && !flagged.contains c && asStrict.isEmpty && asCSimp.isEmpty then
      accepted := accepted + 1
  -- positive control on the real list and the project constants: every strict-list name
  -- is a theorem, and the failure decision of `scripts/Axioms.lean` accepts the project
  let real := strictDefects env
  let mut projConsts : Array Name := #[]
  for (_, idx) in projectModules env do
    projConsts := projConsts ++ env.header.moduleData[idx]!.constNames
  let realFails := kindFailures env recorded projConsts
  lines := lines.push m!"T6: strictTheorems: {strictTheorems.length} names, not theorems: {real.toList}; kindFailures on {projConsts.size} project constants: {realFails.toList}"
  unless real.isEmpty && realFails.isEmpty && !projConsts.isEmpty do
    failures := failures.push m!"T6: strict-list names that are not theorems: {real.toList}; kindFailures: {realFails.toList}; project constants: {projConsts.size}"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"theorem-kind self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"theorem-kind self-test: {controls.length + 1} controls as expected ({rejected} non-theorems rejected by strictDefects, csimpUnlisted and kindFailures; {accepted} theorem accepted; the real strict list and the project constants accepted)"

-- M1-M3: the root module must declare no constants (`importOnlyDefect?`, on which
-- `scripts/Axioms.lean` fails for `rootModule`).
run_meta do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  let mut lines : Array MessageData := #[]
  let mut rejected : Nat := 0
  let mut accepted : Nat := 0
  let controls : List (String × Name × Bool) :=
    [("M1", rootModule, false), ("M2", `PBCatcher.Reflect, true),
     ("M3", `PBCatcher.NoSuchModule, true)]
  for (code, m, expectReject) in controls do
    let r := importOnlyDefect? env m
    lines := lines.push m!"{code}: {m}: {r.getD "declares no constants"}"
    match r, expectReject with
    | some _, true => rejected := rejected + 1
    | none, false => accepted := accepted + 1
    | _, _ => failures := failures.push m!"{code}: importOnlyDefect? {m} = {r}, expected rejected = {expectReject}"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"root module self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"root module self-test: {controls.length} controls as expected ({rejected} rejected, {accepted} accepted)"

/-! ### K: the rule for constructor-index functions of the form Lean generates

Fixtures: inductive types declared with `genCtorIdx` off, so that `T.ctorIdx` and
`T.ctorIdx._impl` are free names, with pairs under these names that deviate from what
`Lean.mkCtorIdx` generates in one respect each; generated pairs to which an attribute is
added; and generated pairs of several shapes (positive controls). `addPair` adds a pair with
the generator's terms (`generatedCtorIdxValue`, `generatedCtorIdxImplValue`) and the
deviation given by `PairSpec`. -/

/-- One deviation from the generated pair. -/
structure PairSpec where
  /-- level parameters of both constants (default: those of `T`) -/
  lps : Option (List Name) := none
  /-- `T.ctorIdx` is an `opaque` constant instead of a definition -/
  ctorOpaque : Bool := false
  /-- `T.ctorIdx` is `unsafe` -/
  ctorUnsafe : Bool := false
  /-- `_impl` is an `opaque` constant (returning 0) instead of a definition -/
  implOpaque : Bool := false
  /-- `_impl` is a safe definition (with the `casesOn` body) -/
  implSafe : Bool := false
  /-- `_impl` returns 0 -/
  implZero : Bool := false
  /-- the type of `_impl` is `id (type of T.ctorIdx)` -/
  implIdType : Bool := false
  /-- the types of both constants are `id (generator's type)` -/
  bothIdType : Bool := false
  /-- level parameters of `_impl` only (default: `lps`) -/
  implLps : Option (List Name) := none

/-- Add `T.ctorIdx` and `T.ctorIdx._impl` with the generator's terms, deviating as `sp`
says, and set `@[implemented_by T.ctorIdx._impl] T.ctorIdx`. -/
def addPair (T : Name) (sp : PairSpec := {}) : MetaM Unit := do
  let some (.inductInfo info) := (← getEnv).find? T | throwError m!"K: no inductive {T}"
  let c := Name.str T "ctorIdx"
  let impl := Name.str c "_impl"
  let lps := sp.lps.getD info.levelParams
  let v ← generatedCtorIdxValue info
  let ty0 ← Meta.inferType v
  let ty ← if sp.bothIdType then Meta.mkAppM ``id #[ty0] else pure ty0
  let ity ← if sp.implIdType then Meta.mkAppM ``id #[ty] else pure ty
  let iv ← if sp.implZero then Meta.forallTelescope ty0 fun xs _ => Meta.mkLambdaFVars xs (mkNatLit 0)
    else if sp.implSafe then pure v else generatedCtorIdxImplValue ty0
  let cSafety : DefinitionSafety := if sp.ctorUnsafe then .unsafe else .safe
  let iSafety : DefinitionSafety := if sp.implSafe then .safe else .unsafe
  let cOpq : OpaqueVal := { name := c, levelParams := lps, type := ty, value := v, isUnsafe := false }
  let cDef : DefinitionVal := { name := c, levelParams := lps, type := ty, value := v, hints := .abbrev, safety := cSafety }
  -- an `opaque` `_impl` (N12) gets a safe body that returns 0
  let zero ← Meta.forallTelescope ty0 fun xs _ => Meta.mkLambdaFVars xs (mkNatLit 0)
  let ilps := sp.implLps.getD lps
  let iOpq : OpaqueVal := { name := impl, levelParams := ilps, type := ity, value := zero, isUnsafe := false }
  let iDef : DefinitionVal := { name := impl, levelParams := ilps, type := ity, value := iv, hints := .opaque, safety := iSafety }
  addDecl (if sp.ctorOpaque then .opaqueDecl cOpq else .defnDecl cDef)
  addDecl (if sp.implOpaque then .opaqueDecl iOpq else .defnDecl iDef)
  setImplementedBy c impl

-- N1: a hand-written `T.ctorIdx` (a `match`) that computes the same function as the
-- generator's term, with the generator's `_impl`: what a changed generator would look like.
set_option genCtorIdx false in
inductive NegA where
  | a | b
def NegA.ctorIdx : NegA → Nat
  | .a => 0
  | .b => 1
unsafe def NegA.ctorIdx._impl : NegA → Nat := fun x => getObjTagNat x
attribute [implemented_by NegA.ctorIdx._impl] NegA.ctorIdx

-- N2: the name pattern on a type that is not inductive.
def NegB := Nat
def NegB.ctorIdx : NegB → Nat := fun _ => 0
unsafe def NegB.ctorIdx._impl : NegB → Nat := fun _ => 0
attribute [implemented_by NegB.ctorIdx._impl] NegB.ctorIdx

-- N3: the generator's `_impl` body under another target name.
set_option genCtorIdx false in
inductive NegC where
  | a | b
def NegC.ctorIdx : NegC → Nat := fun x => NegC.casesOn x 0 1
unsafe def NegC.tagImpl : NegC → Nat := fun x => getObjTagNat x
attribute [implemented_by NegC.tagImpl] NegC.ctorIdx

-- N16: a proposition with the name pattern.
set_option genCtorIdx false in
inductive KProp : Prop where
  | a | b
def KProp.ctorIdx : KProp → Nat := fun _ => 0
unsafe def KProp.ctorIdx._impl : KProp → Nat := fun _ => 0
attribute [implemented_by KProp.ctorIdx._impl] KProp.ctorIdx

-- N6, N7, N8: generated pairs, then `@[extern]` on `T.ctorIdx`, `@[extern]` on `_impl`,
-- `@[export]` on `_impl`.
inductive KExtC where
  | a (n : Nat) | b (n : Nat)
attribute [extern "lean_axiomsneg_bogus_c"] KExtC.ctorIdx
inductive KExtI where
  | a (n : Nat) | b (n : Nat)
attribute [extern "lean_axiomsneg_bogus_i"] KExtI.ctorIdx._impl
inductive KExpI where
  | a (n : Nat) | b (n : Nat)
attribute [export lean_axiomsneg_exp_i] KExpI.ctorIdx._impl

-- N18: a generated pair, then `@[export]` on `T.ctorIdx` itself.
inductive KExpC where
  | a (n : Nat) | b (n : Nat)
attribute [export lean_axiomsneg_exp_c] KExpC.ctorIdx

-- N19, N20: inductive types added by `addDecl` alone, which generates no `casesOn` (the
-- elaborator adds it): N19 without one, N20 with a definition `T.casesOn` without the extra
-- universe level, so that `casesOn` does not eliminate into `Type`. Each gets a pair with
-- `@[implemented_by]`; the rule rejects it before it looks at the values.
run_meta do
  for (T, fake) in [(`AxiomsNeg.KNoCases, false), (`AxiomsNeg.KFakeCases, true)] do
    let ty := mkConst T
    let ctors : List Constructor := [{ name := T ++ `a, type := ty }, { name := T ++ `b, type := ty }]
    let indTy : InductiveType := { name := T, type := mkSort levelOne, ctors := ctors }
    addDecl (.inductDecl [] 0 [indTy] false)
    if fake then
      let cases : DefinitionVal :=
        { name := mkCasesOnName T, levelParams := [], type := mkConst ``Nat,
          value := mkNatLit 0, hints := .abbrev, safety := .safe }
      addDecl (.defnDecl cases)
    let c := Name.str T "ctorIdx"
    let fnTy := mkForall `x .default ty (mkConst ``Nat)
    let zero := mkLambda `x .default ty (mkNatLit 0)
    let cDef : DefinitionVal :=
      { name := c, levelParams := [], type := fnTy, value := zero,
        hints := .abbrev, safety := .safe }
    let iDef : DefinitionVal :=
      { name := Name.str c "_impl", levelParams := [], type := fnTy, value := zero,
        hints := .opaque, safety := .unsafe }
    addDecl (.defnDecl cDef)
    addDecl (.defnDecl iDef)
    setImplementedBy c (Name.str c "_impl")

-- Programmatic pairs, all with `genCtorIdx` off: P1 exact; N4 one constructor; N5 `_impl`
-- returns 0; N9 level parameters swapped on `T.ctorIdx` only; N10 `T.ctorIdx` opaque;
-- N11 `T.ctorIdx` unsafe; N12 `_impl` opaque; N13 `_impl` safe; N14 `_impl` of another (defeq) type; N15 both of a
-- type other than the generator's (defeq); N17 level parameters swapped on `_impl` only.
set_option genCtorIdx false in
inductive PosF where
  | a | b
set_option genCtorIdx false in
structure KOne where
  x : Nat
set_option genCtorIdx false in
inductive NegE where
  | a | b
set_option genCtorIdx false in
inductive KLev.{u, v} (α : Type u) (β : Type v) where
  | a : α → KLev α β
  | b : β → KLev α β
set_option genCtorIdx false in
inductive KOpq where
  | a | b
set_option genCtorIdx false in
inductive KUns where
  | a | b
set_option genCtorIdx false in
inductive KImplOpq where
  | a | b
set_option genCtorIdx false in
inductive KImplSafe where
  | a | b
set_option genCtorIdx false in
inductive KImplTy where
  | a | b
set_option genCtorIdx false in
inductive KCtorTy where
  | a | b
set_option genCtorIdx false in
inductive KLevI.{u, v} (α : Type u) (β : Type v) where
  | a : α → KLevI α β
  | b : β → KLevI α β

run_meta do
  addPair ``PosF
  addPair ``KOne
  addPair ``NegE { implZero := true }
  addPair ``KLev { lps := [Name.mkSimple "v", Name.mkSimple "u"],
                   implLps := [Name.mkSimple "u", Name.mkSimple "v"] }
  addPair ``KOpq { ctorOpaque := true }
  addPair ``KUns { ctorUnsafe := true }
  addPair ``KImplOpq { implOpaque := true }
  addPair ``KImplSafe { implSafe := true }
  addPair ``KImplTy { implIdType := true }
  addPair ``KCtorTy { bothIdType := true }
  addPair ``KLevI { implLps := [Name.mkSimple "v", Name.mkSimple "u"] }

-- G3-G7: generated pairs of other shapes: universe-polymorphic with parameters and an index,
-- mutual, nested, zero constructors.
inductive KPoly.{u, v} (α : Type u) (β : Type v) : Nat → Type (max u v) where
  | a : α → KPoly α β 0
  | b : β → KPoly α β 1
  | c : (n : Nat) → KPoly α β n
mutual
inductive KMutA where
  | leaf
  | node (x : KMutB)
inductive KMutB where
  | nil
  | cons (x : KMutA) (y : KMutB)
end
inductive KNest where
  | leaf
  | node (xs : List KNest)
inductive KEmpty : Type where

-- K: each control with its expected outcome (`none`: accepted; `some s`: rejected with a
-- reason containing `s`), so that the listed rejection cases of `ctorIdxPairDefect?` are hit.
run_meta do
  let mut failures : Array MessageData := #[]
  let mut lines : Array MessageData := #[]
  let controls : List (String × Name × Name × Option String) :=
    [("N1", ``NegA.ctorIdx, ``NegA.ctorIdx._impl, some "value of T.ctorIdx is not"),
     ("N2", ``NegB.ctorIdx, ``NegB.ctorIdx._impl, some "not an inductive type"),
     ("N3", ``NegC.ctorIdx, ``NegC.tagImpl, some "not named T.ctorIdx._impl"),
     ("N4", ``KOne.ctorIdx, ``KOne.ctorIdx._impl, some "one constructor"),
     ("N5", ``NegE.ctorIdx, ``NegE.ctorIdx._impl, some "value of T.ctorIdx._impl is not"),
     ("N6", ``KExtC.ctorIdx, ``KExtC.ctorIdx._impl, some "KExtC.ctorIdx carries @[extern]"),
     ("N7", ``KExtI.ctorIdx, ``KExtI.ctorIdx._impl, some "KExtI.ctorIdx._impl carries @[extern]"),
     ("N8", ``KExpI.ctorIdx, ``KExpI.ctorIdx._impl, some "carries @[export]"),
     ("N9", ``KLev.ctorIdx, ``KLev.ctorIdx._impl, some "level parameters differ"),
     ("N10", ``KOpq.ctorIdx, ``KOpq.ctorIdx._impl, some "T.ctorIdx is not a definition"),
     ("N11", ``KUns.ctorIdx, ``KUns.ctorIdx._impl, some "T.ctorIdx is not safe"),
     ("N12", ``KImplOpq.ctorIdx, ``KImplOpq.ctorIdx._impl, some "_impl is not a definition"),
     ("N13", ``KImplSafe.ctorIdx, ``KImplSafe.ctorIdx._impl, some "_impl is not unsafe"),
     ("N14", ``KImplTy.ctorIdx, ``KImplTy.ctorIdx._impl, some "another type than T.ctorIdx"),
     ("N15", ``KCtorTy.ctorIdx, ``KCtorTy.ctorIdx._impl, some "type of T.ctorIdx is not the generator's"),
     ("N16", ``KProp.ctorIdx, ``KProp.ctorIdx._impl, some "proposition former"),
     ("N17", ``KLevI.ctorIdx, ``KLevI.ctorIdx._impl, some "level parameters differ"),
     ("N18", ``KExpC.ctorIdx, ``KExpC.ctorIdx._impl, some "KExpC.ctorIdx carries @[export]"),
     ("N19", `AxiomsNeg.KNoCases.ctorIdx, `AxiomsNeg.KNoCases.ctorIdx._impl, some "T has no casesOn"),
     ("N20", `AxiomsNeg.KFakeCases.ctorIdx, `AxiomsNeg.KFakeCases.ctorIdx._impl,
        some "T.casesOn does not eliminate into Type"),
     ("B1", ``Nat.ctorIdx, Name.str ``Nat.ctorIdx "_impl", some "runtime builtin type"),
     ("I2", ``innocent, ``innocentImpl, some "not named T.ctorIdx"),
     ("P1", ``PosF.ctorIdx, ``PosF.ctorIdx._impl, none),
     ("G1", ``Sat.PB.Literal.ctorIdx, ``Sat.PB.Literal.ctorIdx._impl, none),
     ("G2", ``Option.ctorIdx, ``Option.ctorIdx._impl, none),
     ("G3", ``KPoly.ctorIdx, ``KPoly.ctorIdx._impl, none),
     ("G4", ``KMutA.ctorIdx, ``KMutA.ctorIdx._impl, none),
     ("G5", ``KMutB.ctorIdx, ``KMutB.ctorIdx._impl, none),
     ("G6", ``KNest.ctorIdx, ``KNest.ctorIdx._impl, none),
     ("G7", ``KEmpty.ctorIdx, ``KEmpty.ctorIdx._impl, none)]
  -- controls whose reason must equal `s` (the others: contain it)
  let exact : List String := ["I2"]
  let env ← getEnv
  let mut rejected : Nat := 0
  let mut accepted : Nat := 0
  for (code, c, impl, expect) in controls do
    -- every fixture except B1 carries the attribute under test
    if code != "B1" then
      unless Compiler.getImplementedBy? env c == some impl do
        failures := failures.push m!"{code}: fixture {c} is not implemented by {impl}"
    let r ← ctorIdxPairDefect? c impl
    lines := lines.push m!"{code}: {c} → {impl}: {r.getD "accepted"}"
    match expect, r with
    | none, none => accepted := accepted + 1
    | some s, some why =>
      if (if exact.contains code then why == s else (why.splitOn s).length > 1) then
        rejected := rejected + 1
      else failures := failures.push m!"{code}: rejected for '{why}', expected a reason containing (I2: equal to) '{s}'"
    | _, _ => failures := failures.push m!"{code}: ctorIdxPairDefect? = {r}, expected {expect}"
  -- the audit counts @[extern] whether or not the constant also has @[implemented_by]
  let a6 := nativeImplAttrs env ``KExtC.ctorIdx
  lines := lines.push m!"X1: KExtC.ctorIdx has {repr a6}"
  unless a6.contains .extern && a6.contains (.implementedBy ``KExtC.ctorIdx._impl) do
    failures := failures.push m!"X1: nativeImplAttrs does not report both attributes of KExtC.ctorIdx"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"ctorIdx rule self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"ctorIdx rule self-test: {controls.length + 1} controls as expected ({rejected} deviating pairs rejected, each for its expected reason; {accepted} generated pairs accepted; X1 extern counted beside implemented_by)"

/-! ### W1: axiom lists stored in `.olean` files

`Lean.exportedAxiomsExt` is private to `Lean.Util.CollectAxioms`; the control finds it
by name and reads its state through a structure of the same layout. -/

structure StoredAxioms where
  importedModuleEntries : Array (Array (Name × Array Name)) := #[]
instance : Inhabited StoredAxioms := ⟨{}⟩

abbrev StoredAxiomsExt := PersistentEnvExtension (Name × Array Name) (Name × Array Name) StoredAxioms

unsafe def storedAxiomsExtImpl : IO StoredAxiomsExt := do
  for e in ← persistentEnvExtensionsRef.get do
    if e.name.toString == "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt" then
      return unsafeCast e
  throw (IO.userError "exportedAxiomsExt not found")

@[implemented_by storedAxiomsExtImpl] opaque storedAxiomsExt : IO StoredAxiomsExt

run_meta do
  let env ← getEnv
  let thms := (projectCopies env).filter fun ci => match ci with | .thmInfo _ => true | _ => false
  let before ← (thms.mapM axiomsOfInfo).run' {}
  let caBefore ← thms.mapM fun ci => collectAxioms ci.name
  let ext ← storedAxiomsExt
  let projIdx := (projectModules env).map (·.2)
  let emptyAll (i : Nat) (es : Array (Name × Array Name)) : Array (Name × Array Name) :=
    if projIdx.contains i then es.map fun e => (e.1, #[]) else es
  modifyEnv fun env => ext.modifyState env fun s =>
    { s with importedModuleEntries := s.importedModuleEntries.mapIdx emptyAll }
  let after ← (thms.mapM axiomsOfInfo).run' {}
  let caAfter ← thms.mapM fun ci => collectAxioms ci.name
  setEnv env
  let mut changed : Nat := 0
  let mut shrunk : Nat := 0
  for i in [0:thms.size] do
    unless before[i]! == after[i]! do changed := changed + 1
    if caAfter[i]!.size < caBefore[i]!.size then shrunk := shrunk + 1
  let line := m!"W1: all stored lists of {projIdx.size} project modules emptied: {thms.size} theorem copies, axiomsOfInfo changed for {changed}, collectAxioms lost axioms for {shrunk}"
  unless thms.size > 0 && changed == 0 && shrunk > 0 do
    throwError m!"stored axiom list self-test failed: {line}"
  logInfo m!"stored axiom list self-test: {line}"

-- W2: a copy of a project theorem with the value `sorryAx`.
run_meta do
  let c := ``PaleyShowcase.paley13_no_is4
  let .thmInfo v ← getConstInfo c | throwError "W2: {c} is not a theorem"
  let forged := ConstantInfo.thmInfo
    { v with value := mkApp2 (mkConst ``sorryAx [Level.zero]) v.type (mkConst ``Bool.false) }
  let (honest, copy, byName) ← (do
    return (← axiomsOfInfo (.thmInfo v), ← axiomsOfInfo forged, ← axiomsOf c) : AxM _).run' {}
  let line := m!"W2: {c}: axiomsOfInfo of the stored copy {honest}, of the forged copy {copy}, axiomsOf on the name {byName}"
  unless copy.contains ``sorryAx && !byName.contains ``sorryAx && honest == byName do
    throwError m!"copy self-test failed: {line}"
  logInfo m!"copy self-test: {line}"

/-! ### W3: cycles -/

set_option warn.sorry false in
inductive CycBad where
  | mk : (n : Nat) → n = sorry → CycBad

set_option warn.sorry false in
mutual
inductive CycM1 where
  | m1 : CycM2 → CycM1
  | base : CycM1
inductive CycM2 where
  | m2 : CycM1 → (n : Nat) → n = sorry → CycM2
end

/-- The axioms reachable from `c` without a cache (a fresh visited set per query),
with the edges of `axiomsOf`. -/
partial def axiomsNoCache (c : Name) : StateT NameSet CoreM NameSet := do
  if (← get).contains c then return {}
  modify (·.insert c)
  let env := (← getEnv).setExporting false
  let own := match env.getModuleIdxFor? c with
    | some i => isProjectModule env.header.moduleNames[i.toNat]!
    | none => true
  unless own do return (← collectAxioms c).foldl (·.insert ·) {}
  let some ci := env.find? c | return {}
  let (deps, self) := constDeps ci
  let mut acc : NameSet := if self then ({} : NameSet).insert c else {}
  for d in deps do acc := (← axiomsNoCache d).foldl (·.insert ·) acc
  return acc

run_meta do
  let orders : List (String × Array Name) :=
    [("CycBad, constructor first", #[``CycBad.mk, ``CycBad]),
     ("CycBad, type first", #[``CycBad, ``CycBad.mk]),
     ("CycM, CycM1.m1 first", #[``CycM1.m1, ``CycM1, ``CycM2, ``CycM2.m2, ``CycM1.base]),
     ("CycM, CycM2.m2 first", #[``CycM2.m2, ``CycM1.base, ``CycM1, ``CycM2, ``CycM1.m1]),
     ("CycM, CycM1 first", #[``CycM1, ``CycM2.m2, ``CycM1.m1, ``CycM2, ``CycM1.base])]
  let mut checked : Nat := 0
  let mut failures : Array MessageData := #[]
  for (label, order) in orders do
    let shared ← (order.mapM axiomsOf).run' {}
    for c in order, axs in shared do
      checked := checked + 1
      let ref := ((← (axiomsNoCache c).run' {}).toArray.qsort Name.lt)
      unless axs == ref && ref.contains ``sorryAx do
        failures := failures.push m!"W3 {label}: {c}: shared cache {axs}, without cache {ref}"
  unless failures.isEmpty do
    throwError m!"cycle self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"cycle self-test: W3: {checked} queries in {orders.length} orders equal the traversal without a cache, each with sorryAx"

end AxiomsNeg
