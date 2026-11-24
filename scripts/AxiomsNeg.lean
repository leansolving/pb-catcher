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
* I1: the `@[implemented_by]` fixture `innocent` is flagged by
  `nativeImplAttrs`, and the module filter `isProjectModule` excludes this
  script and the audit library.
* K (the rule `ctorIdxPairDefect?` for constructor-index functions of the
  form Lean generates), each control with its expected reason so that every
  rejection branch is hit: N1 a hand-written `T.ctorIdx` (a `match`, the same
  function as the generator's term); N2 a type that is not inductive; N3
  another `_impl` name; N4 a one-constructor type with the generator's terms;
  N5 an `_impl` returning 0; N6, N7 a generated pair with `@[extern]` on
  `T.ctorIdx` or on `_impl`; N8 `@[export]` on `_impl`; N9 swapped level
  parameters; N10 `T.ctorIdx` opaque; N11 `T.ctorIdx` unsafe; N12 `_impl`
  opaque; N13 `_impl` safe; N14 `_impl` of another (defeq) type; N15 a
  `T.ctorIdx` type other than the generator's; N16 a proposition; B1 a
  runtime builtin type (`Nat`); I2 the fixture `innocent`. Accepted: P1 a
  pair built with the generator's terms, and generated pairs G1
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
  -- C1-C5
  unless Compiler.hasCSimpAttribute env ``slowId_eq_fastId do
    failures := failures.push m!"C1: @[csimp] theorem not detected by hasCSimpAttribute"
  lines := lines.push m!"C2: hasCSimpAttribute after the section: {Compiler.hasCSimpAttribute env ``slowIdL_eq_fastIdL}"
  let recorded := csimpRecorded env
  for (code, c, flag) in [("C1", ``slowId_eq_fastId, true), ("C2", ``slowIdL_eq_fastIdL, true),
      ("C3", ``ScopedCSimp.slowIdS_eq_fastIdS, true), ("C4", ``slowIdU_eq_fastIdU, true),
      ("C5", ``slowIdLU_eq_fastIdLU, true)] do
    let (cands, unlisted) := csimpUnlisted env recorded #[c]
    lines := lines.push m!"{code}: candidate {cands.contains c}, flagged {unlisted.contains c}"
    unless unlisted.contains c == flag do
      failures := failures.push m!"{code}: csimpUnlisted flags {c}: {unlisted.contains c}, expected {flag}"
  unless recorded.contains ``ScopedCSimp.slowIdS_eq_fastIdS do
    failures := failures.push m!"C3: scoped @[csimp] entry not recorded by csimpRecorded"
  -- D1
  let decideTally := tallyNative env (← nativeAxiomsOf ``p1).toList
  lines := lines.push m!"D1: p1 tally: {decideTally.decide.size} native_decide, failures {decideTally.failures.toList}"
  unless decideTally.decide.size == 1 && !decideTally.failures.isEmpty do
    failures := failures.push m!"D1: native_decide theorem p1 not rejected as native_decide"
  let fastTally := tallyNative env (← nativeAxiomsOf ``ChromaticShowcase.petersen_chi).toList
  unless fastTally.fast ≥ 1 && fastTally.failures.isEmpty do
    failures := failures.push m!"D1: fast-checker theorem petersen_chi not accepted: {fastTally.failures.toList}"
  -- S1, R1, F1
  for (code, c, flag) in [("S1", ``slowNormUser, true), ("R1", ``rNormUser, true),
      ("F1", ``fastNormUser, false)] do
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
  logInfo m!"csimp, native_decide, normalizer and implemented_by self-test: 10 controls as expected"

-- E1-E3
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  let mut lines : Array MessageData := #[]
  let mut checked : Nat := 0
  for (code, c, expect) in [("E1", ``«_native».forgeFast.ax_1, false), ("E2", ``e2, false),
      ("E3", ``PaleyShowcase.paley13_no_is4, true)] do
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
      unless r == expect do
        failures := failures.push m!"{code}: {ax} re-evaluates to {r}, expected {expect}"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"re-evaluation self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"re-evaluation self-test: 3 controls, {checked} native axioms, 2 forged rejected and 1 genuine accepted as expected"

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
  let iOpq : OpaqueVal := { name := impl, levelParams := lps, type := ity, value := zero, isUnsafe := false }
  let iDef : DefinitionVal := { name := impl, levelParams := lps, type := ity, value := iv, hints := .opaque, safety := iSafety }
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

-- Programmatic pairs, all with `genCtorIdx` off: P1 exact; N4 one constructor; N5 `_impl`
-- returns 0; N9 swapped level parameters; N10 `T.ctorIdx` opaque; N11 `T.ctorIdx` unsafe;
-- N12 `_impl` opaque; N13 `_impl` safe; N14 `_impl` of another (defeq) type; N15 both of a
-- type other than the generator's (defeq).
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

run_meta do
  addPair ``PosF
  addPair ``KOne
  addPair ``NegE { implZero := true }
  addPair ``KLev { lps := [Name.mkSimple "v", Name.mkSimple "u"] }
  addPair ``KOpq { ctorOpaque := true }
  addPair ``KUns { ctorUnsafe := true }
  addPair ``KImplOpq { implOpaque := true }
  addPair ``KImplSafe { implSafe := true }
  addPair ``KImplTy { implIdType := true }
  addPair ``KCtorTy { bothIdType := true }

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
-- reason containing `s`), so that every rejection branch of `ctorIdxPairDefect?` is hit.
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
      if (why.splitOn s).length > 1 then rejected := rejected + 1
      else failures := failures.push m!"{code}: rejected for '{why}', expected a reason containing '{s}'"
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

end AxiomsNeg
