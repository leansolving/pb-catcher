/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.Tests.OPBParse

/-!
Differential test of the OPB parser on large data: `parseOPBNamed`
(byte-level) against `parseOPBNamedRef` (the earlier string-based parser),
with the harness of `PBCatcher/Tests/OPBParse.lean`. Run from the project root
after `lake build`, with the precompiled library loaded (both parsers then
run as native code):

    lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib \
      --run applications/difftest_opb.lean files LIST [REF_LIMIT_MB]
    lake env lean --load-dynlib=... --run applications/difftest_opb.lean fuzz SEED N M

(`.so` in place of `.dylib` on Linux.) `files`: `LIST` has one OPB path per
line (empty lines and lines starting with `#` skipped); files larger than
`REF_LIMIT_MB` (default 400) are parsed with the new parser only (the
reference parser needs about 30 times the file size in memory). Per file one
line `RESULT<TAB>path<TAB>bytes<TAB>outcome<TAB>new_ms<TAB>ref_ms<TAB>detail`
with outcome `SAME_OK`, `SAME_ERR`, `MISMATCH`, or `NEW_ONLY_OK` /
`NEW_ONLY_ERR` for a file above the limit. `fuzz`: `N` random files and `M`
mutations of each (see `campaign`). Exit code 1 iff any mismatch, or no file
was compared with the reference parser (no round trip for `fuzz`).
-/

open PBCatcher PBCatcher.Tests.OPBParse

/-- Opaque barrier: keeps the compiler from moving the parse past the timestamps. -/
@[noinline] def forceR (r : Except String OPBInstance) : IO (Except String OPBInstance) :=
  pure r

def summary : Except String OPBInstance → String
  | .ok i => s!"{i.numVars} vars, {i.constrs.size} constraints, \
      {i.constrs.foldl (fun a c => a + c.terms.length) 0} terms"
  | .error e => s!"error: {e}"

/-- `(good, compared)`: `compared` is false for a file above the limit (new parser only). -/
def runFile (path : String) (refLimit : Nat) : IO (Bool × Bool) := do
  let src ← IO.FS.readFile path
  let bytes := src.utf8ByteSize
  let t0 ← IO.monoMsNow
  let rNew ← forceR (parseOPBNamed src)
  let t1 ← IO.monoMsNow
  if bytes > refLimit then
    let outcome := match rNew with | .ok _ => "NEW_ONLY_OK" | .error _ => "NEW_ONLY_ERR"
    IO.println s!"RESULT\t{path}\t{bytes}\t{outcome}\t{t1 - t0}\t-\t{summary rNew}"
    return (true, false)
  let t2 ← IO.monoMsNow
  let rRef ← forceR (parseOPBNamedRef src)
  let t3 ← IO.monoMsNow
  let (outcome, good) := match rNew, rRef with
    | .ok a, .ok b => if a.sameAs b then ("SAME_OK", true) else ("MISMATCH", false)
    | .error _, .error _ => ("SAME_ERR", true)
    | _, _ => ("MISMATCH", false)
  let detail := if good then summary rNew else s!"new: {summary rNew} | ref: {summary rRef}"
  IO.println s!"RESULT\t{path}\t{bytes}\t{outcome}\t{t1 - t0}\t{t3 - t2}\t{detail}"
  return (good, true)

def main (args : List String) : IO UInt32 := do
  match args with
  | "files" :: list :: rest =>
    let limitMB := (rest.head?.bind String.toNat?).getD 400
    let paths := ((← IO.FS.readFile list).splitOn "\n").map (·.trimAscii.toString)
      |>.filter fun l => !l.isEmpty && !l.startsWith "#"
    let mut bad := 0
    let mut compared := 0
    for p in paths do
      let (good, cmp) ← runFile p (limitMB * 1000000)
      unless good do bad := bad + 1
      if cmp then compared := compared + 1
    IO.println s!"files: {paths.length}, compared with the reference parser: {compared}, \
      mismatches: {bad}"
    if compared == 0 then IO.eprintln "no file was compared with the reference parser"
    return if bad == 0 && compared > 0 then 0 else 1
  | ["fuzz", seed, n, m] =>
    let (some seed', some n', some m') := (seed.toNat?, n.toNat?, m.toNat?)
      | IO.eprintln "usage: fuzz SEED N M (SEED, N and M natural numbers)"
        return 2
    let c := campaign seed' n' m'
    for f in c.failures do IO.println s!"FAIL\t{f}"
    IO.println s!"fuzz seed {seed}: {c.roundTrip} round trips, {c.mutOk + c.mutErr} mutations \
      ({c.mutOk} accepted, {c.mutErr} rejected by both), {c.failures.size} failures"
    if c.roundTrip == 0 then IO.eprintln "no round trip was compared"
    return if c.failures.isEmpty && c.roundTrip > 0 then 0 else 1
  | _ =>
    IO.eprintln "usage: files LIST [REF_LIMIT_MB] | fuzz SEED N M"
    return 2
