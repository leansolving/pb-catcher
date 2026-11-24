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
  `nativeImplAttr?`, and the module filter `isProjectModule` excludes this
  script and the audit library.
* K (the rule `ctorIdxPairDefect?` for the constructor-index functions that
  Lean generates): rejected are N1, a hand-written `T.ctorIdx` with an `_impl`
  returning 0; N2, the name pattern on a type that is not inductive; N3, the
  generator's `_impl` body under another target name; N4, the generator's
  `_impl` body with a `T.ctorIdx` that returns 0; N5, the generator's
  `T.ctorIdx` with an `_impl` returning 0; I2, the fixture `innocent`.
  Accepted are P1, a pair built here with the generator's terms, and the
  generated pairs G1 (`Sat.PB.Literal`) and G2 (`Option`).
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
  let attr := nativeImplAttr? env ``innocent
  lines := lines.push m!"I1: innocent has {repr attr}"
  unless attr == some (.implementedBy ``innocentImpl) do
    failures := failures.push m!"I1: @[implemented_by] fixture not flagged by nativeImplAttr?"
  unless (nativeImplAttr? env ``innocentImpl).isNone do
    failures := failures.push m!"I1: plain definition innocentImpl flagged by nativeImplAttr?"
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

/-! ### K: the rule for compiler-generated constructor-index functions

Fixtures: inductive types declared with `genCtorIdx` off, so that `T.ctorIdx` and
`T.ctorIdx._impl` are free names, and pairs under these names that deviate from what
`Lean.mkCtorIdx` generates. N5 and P1 are added programmatically with the generator's exact
`T.ctorIdx` value (`generatedCtorIdxValue`), so that only the `_impl` differs. -/

-- N1: a hand-written `T.ctorIdx` (a `match`, not the generator's `casesOn` term) and an
-- `_impl` that returns 0.
set_option genCtorIdx false in
inductive NegA where
  | a | b
def NegA.ctorIdx : NegA → Nat
  | .a => 0
  | .b => 1
unsafe def NegA.ctorIdx._impl : NegA → Nat := fun _ => 0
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

-- N4: the generator's `_impl` body, but `T.ctorIdx` is the constant 0.
set_option genCtorIdx false in
inductive NegD where
  | a | b
def NegD.ctorIdx : NegD → Nat := fun _ => 0
unsafe def NegD.ctorIdx._impl : NegD → Nat := fun x => getObjTagNat x
attribute [implemented_by NegD.ctorIdx._impl] NegD.ctorIdx

-- N5 (`_impl` returns 0) and P1 (the generator's pair), with the generator's `T.ctorIdx`.
set_option genCtorIdx false in
inductive NegE where
  | a | b
set_option genCtorIdx false in
inductive PosF where
  | a | b

run_meta do
  for (T, good) in [(``NegE, false), (``PosF, true)] do
    let some (.inductInfo info) := (← getEnv).find? T | throwError m!"K: no inductive {T}"
    let c := Name.str T "ctorIdx"
    let impl := Name.str c "_impl"
    let v ← generatedCtorIdxValue info
    let ty ← Meta.inferType v
    let dv : DefinitionVal :=
      { name := c, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
    addDecl (.defnDecl dv)
    let iv ← if good then generatedCtorIdxImplValue ty else
      Meta.forallTelescope ty fun args _ => Meta.mkLambdaFVars args (mkNatLit 0)
    let idv : DefinitionVal :=
      { name := impl, levelParams := [], type := ty, value := iv, hints := .opaque, safety := .unsafe }
    addDecl (.defnDecl idv)
    setImplementedBy c impl

-- K: N1-N5 and I2 rejected, P1 and two generated pairs (a project type and a Lean type)
-- accepted.
run_meta do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  let mut lines : Array MessageData := #[]
  let controls : List (String × Name × Bool) :=
    [("N1", ``NegA.ctorIdx, false), ("N2", ``NegB.ctorIdx, false), ("N3", ``NegC.ctorIdx, false),
     ("N4", ``NegD.ctorIdx, false), ("N5", ``NegE.ctorIdx, false), ("I2", ``innocent, false),
     ("P1", ``PosF.ctorIdx, true), ("G1", ``Sat.PB.Literal.ctorIdx, true),
     ("G2", ``Option.ctorIdx, true)]
  for (code, c, accept) in controls do
    let some t := Compiler.getImplementedBy? env c
      | failures := failures.push m!"{code}: fixture {c} has no @[implemented_by]"
    let r ← ctorIdxPairDefect? c t
    lines := lines.push m!"{code}: {c} → {t}: {r.getD "accepted"}"
    unless r.isNone == accept do
      failures := failures.push m!"{code}: ctorIdxPairDefect? {c} = {r}, expected accepted = {accept}"
  logInfo (MessageData.joinSep lines.toList "\n")
  unless failures.isEmpty do
    throwError m!"ctorIdx rule self-test failed:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"ctorIdx rule self-test: {controls.length} controls as expected (6 deviating pairs rejected, 3 generated pairs accepted)"

end AxiomsNeg
