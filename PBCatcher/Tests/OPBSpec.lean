/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.OPBSpec
import PBCatcher.Tests.OPBParse

/-!
# Regression test: OPB specification reader vs parser

`PBCatcher.OPBSpec.opbSpec` (the declarative specification, over `List Char`)
against `parseOPBNamed` (byte-level parser): both reject, or both accept with
structurally equal results. `PBCatcher/OPBRefine.lean` proves the agreement for
every input; these checks guard the proof's statement against a slip in the
specification's executable reading. Inputs: the edge cases and the random and
mutated files of `Tests/OPBParse.lean`, and every `.opb` file under
`PBCatcher/Tests/data/` and `applications/` (the largest is 163 kB). The
checks run in the interpreter at build time; the whole file takes about 4 s.
-/

namespace PBCatcher.Tests.OPBSpecTest

open PBCatcher PBCatcher.Tests.OPBParse

/-- Compare `opbSpec` and `parseOPBNamed` on `src`. -/
def compareSpec (src : String) : Verdict :=
  match parseOPBNamed src, OPBSpec.opbSpec src with
  | .ok a, some b => if a.sameAs b then .sameOk else .mismatch "both accept, results differ"
  | .error _, none => .sameErr
  | .ok _, none => .mismatch "parser accepts, specification rejects"
  | .error e, some _ => .mismatch s!"parser rejects ({e}), specification accepts"

/-- `n` random files and `m` mutations of each (generator of `Tests/OPBParse`). -/
def campaignSpec (seed n m : Nat) : Nat × Nat × Array String := Id.run do
  let mut g : Rng := ⟨seed.toUInt64⟩
  let mut ok := 0
  let mut err := 0
  let mut fails : Array String := #[]
  for i in [0:n] do
    let (size, g1) := g.below 25
    let (src, _, g2) := genFile g1 size
    g := g2
    for k in [0:m+1] do
      let (j, g1) := g.below 3
      let (src', g2) := if k == 0 then (src, g1) else mutate g1 src (j + 1)
      g := g2
      match compareSpec src' with
      | .sameOk => ok := ok + 1
      | .sameErr => err := err + 1
      | .mismatch d => fails := fails.push s!"file {i}, mutation {k}: {d}:\n{repr src'}"
  return (ok, err, fails)

end PBCatcher.Tests.OPBSpecTest

open PBCatcher PBCatcher.Tests.OPBParse PBCatcher.Tests.OPBSpecTest in
#eval show IO Unit from do
  for (what, ok, src) in edgeCases do
    match compareSpec src with
    | .mismatch d => throw (IO.userError s!"OPB spec edge case '{what}': {d}")
    | .sameOk => unless ok do throw (IO.userError s!"OPB spec edge case '{what}': accepted")
    | .sameErr => if ok then throw (IO.userError s!"OPB spec edge case '{what}': rejected")
  IO.println s!"OPB spec edge cases: {edgeCases.length} agree with the parser"

open PBCatcher PBCatcher.Tests.OPBParse PBCatcher.Tests.OPBSpecTest in
#eval show IO Unit from do
  let mut files : Array System.FilePath := #[]
  for dir in ["PBCatcher/Tests/data", "applications"] do
    files := files ++ (← System.FilePath.walkDir dir).filter (·.extension == some "opb")
  let mut ok := 0
  let mut err := 0
  for f in files.qsort (·.toString < ·.toString) do
    match compareSpec (← IO.FS.readFile f) with
    | .sameOk => ok := ok + 1
    | .sameErr => err := err + 1
    | .mismatch d => throw (IO.userError s!"OPB spec file {f}: {d}")
  unless ok ≥ 130 do throw (IO.userError s!"OPB spec files: only {ok} parsed")
  IO.println s!"OPB spec files: {ok} accepted and {err} rejected by both, equal results"

open PBCatcher PBCatcher.Tests.OPBParse PBCatcher.Tests.OPBSpecTest in
#eval show IO Unit from do
  let (ok, err, fails) := campaignSpec 20261123 500 6
  unless fails.isEmpty do
    throw (IO.userError s!"OPB spec random: {fails.size} failures, first:\n{fails[0]!}")
  IO.println s!"OPB spec random: {ok} accepted and {err} rejected by both, equal results"
