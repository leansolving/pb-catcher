/-
NEGATIVE CONTROL of the kernel replay `scripts/replay.sh`; it contains a forged
theorem on purpose. Not part of the project: the file lies outside every
`lean_lib` root, no module imports it, and only `scripts/replay_neg.sh` compiles
it, into directories under `.lake/replay_neg/`.

`forged` is a theorem with the false statement `forgedF () = forgedG ()`, added
with the kernel check switched off (`debug.skipKernelTC`). The statement is not of
the `@[csimp]` form `@f = @g`, and its value `Eq.refl (forgedF ())` uses no
`unsafe` constant, so on replay the kernel rejects it with a type mismatch, not
with an unknown constant. `usesForged` is an honest theorem that uses it to derive
`False`, checked by the kernel when this file is compiled. Both are theorems
without axioms that no check of the axiom audit rejects (`collectAxioms`,
`csimpUnlisted`, `kindFailures`; evaluated with a fixture kept outside the
repository); only the replay rejects them.
-/
import Lean

open Lean

namespace ReplayNegFixture

def forgedF (_ : Unit) : Bool := false
def forgedG (_ : Unit) : Bool := true

set_option debug.skipKernelTC true in
run_meta do
  let lhs := mkApp (mkConst ``forgedF) (mkConst ``Unit.unit)
  let rhs := mkApp (mkConst ``forgedG) (mkConst ``Unit.unit)
  let ty ← Meta.mkEq lhs rhs
  let v ← Meta.mkEqRefl lhs
  addDecl (.thmDecl { name := `ReplayNegFixture.forged, levelParams := [], type := ty, value := v })

theorem usesForged : False := Bool.false_ne_true forged

-- What the axiom audit sees: two theorems without axioms.
#print axioms usesForged

run_meta do
  let env ← getEnv
  for c in [`ReplayNegFixture.forged, ``usesForged] do
    let kind := match env.find? c with
      | some (.thmInfo _) => "theorem"
      | some _ => "not a theorem"
      | none => "missing"
    logInfo m!"fixture: {c} is a {kind}, axioms {← collectAxioms c}"

end ReplayNegFixture
