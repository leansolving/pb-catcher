/-
Self-test of the native-axiom classifier of the axiom audit.

Run after `lake build`:

    lake env lean scripts/AxiomsNeg.lean

Declares forged and wrapped native axioms (negative controls) and genuine ones
(positive controls) and checks that `PBCatcher.AxiomAudit.classifyNative`,
the classifier that `scripts/Axioms.lean` applies to the project, rejects
every negative control and accepts every positive one with the expected kind.
Any mismatch fails the run with a nonzero exit code. Some controls evaluate
the verified checker in the interpreter on an empty proof, which is
rejected at once; nothing here is part of the project's theorems.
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

-- N4-N8: `native_decide` on terms that reach a checker constant.
theorem n4 : wrappedCheck #[] 0 [] [] "" = false := by native_decide
theorem n5 : (wrappedClaim #[] 0 [] 0 [] "").isNone = true := by native_decide
theorem n6 : wrappedClaimBool #[] 0 [] 0 [] "" .unsat = false := by native_decide
theorem n7 : innocent () = true := by native_decide
theorem n8 : Fast.checkProofBoolFast #[] 0 [] [] "" = false := by native_decide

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
   (``p1, some .decide),
   (``p2, some .decide),
   (``p3, some .decide),
   (``PaleyShowcase.paley13_no_is4, some .fast),
   (``ChromaticShowcase.petersen_chi, some .fast)]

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

end AxiomsNeg
