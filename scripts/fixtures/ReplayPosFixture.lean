/-
POSITIVE CONTROL of the kernel replay `scripts/replay.sh` (an honest module). Not
part of the project: the file lies outside every `lean_lib` root, no module imports
it, and only `scripts/replay_neg.sh` compiles it, into directories under
`.lake/replay_neg/`. `scripts/replay_neg.sh` also plants its `.olean` as a
module-system part file (`.olean.server`) next to the forged module of
`ReplayNegFixture.lean`, a part that `leanchecker` replays in place of the `.olean`.
-/
namespace ReplayPosFixture

def honestF (_ : Unit) : Bool := false

theorem honest : honestF () = false := rfl

end ReplayPosFixture
