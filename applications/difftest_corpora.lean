/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.Tests.Differential

/-!
Step-level differential test (verified step loop vs fast step loop, the
harness `runOneClaim` of `PBCatcher/Tests/Differential.lean`) on a list of
(OPB, proof) pairs, including proofs that must be rejected. Run from the
project root after `lake build`, with the precompiled checker loaded (the
interpreter overflows its stack in `pbcDepth` on proofs above about 20k steps):

    lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib \
      --run applications/difftest_corpora.lean LIST.tsv [FULL_EVERY] [name ...]

(`.so` in place of `.dylib` on Linux.) `LIST.tsv`: one tab-separated row `name  opb  proof` per instance; relative
paths are relative to the directory of `LIST.tsv`; empty lines and lines
starting with `#` are skipped. `FULL_EVERY` (default 1): the whole database is
compared after every `FULL_EVERY`-th step; after every other step the verdict,
the size, the newest constraint, the core set, the orders and the objective
fields are compared. Names restrict the run.

Per instance one line `RESULT<TAB>name<TAB>outcome<TAB>steps<TAB>compared<TAB>ms<TAB>detail`:
- `ACCEPT_SAME`: both loops accept every step with equal states, and the
  conclusion and the claim agree (also with the runtime entry `proofClaimFast?`);
- `REJECT_SAME`: both loops reject step `k` (0-based, `detail`), their states
  agree after every step before it, and `proofClaimFast?` rejects the proof;
- `MISMATCH`: any difference (`detail` gives the step and both verdicts);
- `PARSE_OPB`, `PARSE_PROOF`: the instance or the proof does not parse (both
  loops consume the same parsed step list, so nothing is compared); a proof
  that the parser rejects and for which `proofClaimFast?` gives a claim is a
  `MISMATCH`.
`steps` is the number of top-level proof steps, `compared` the number of
steps whose verdicts were compared. Subproof steps (inside `pbc`, `red`,
`dom`, ...) are part of their top-level step. Exit code 1 iff any MISMATCH
or ERROR, or no instance was compared (`ACCEPT_SAME` or `REJECT_SAME`; an
empty list, a name filter that matches no row, or only `PARSE_*` rows).
-/

open PBCatcher.Reflect PBCatcher.Tests.Differential

/-- The text after the last occurrence of `pat` in `s`. -/
def afterLast (s pat : String) : String :=
  match (s.splitOn pat).getLast? with
  | some t => t
  | none => ""

def resolve (dir p : String) : String :=
  if p.startsWith "/" then p else dir ++ "/" ++ p

def oneLine (s : String) : String :=
  String.intercalate " | " ((s.splitOn "\n").map (·.trimAscii.toString))

def runInstance (name opbPath proofPath : String) (fullEvery : Nat) :
    IO (String × Nat × Nat × String) := do
  let opbStr ← IO.FS.readFile opbPath
  let proofStr ← IO.FS.readFile proofPath
  let inst ← match PBCatcher.parseOPBNamed opbStr with
    | .ok r => pure r
    | .error e => return ("PARSE_OPB", 0, 0, e)
  let proof ← match PBCatcher.parseVeriPBProofWith
      (PBCatcher.VarTable.ofList inst.names inst.numVars) proofStr with
    | .ok p => pure p
    | .error e =>
      -- the runtime entry point must reject a proof that the parser rejects
      let obj : Objective := match inst.objective with
        | some o => o.terms
        | none => []
      let offset : Int := match inst.objective with
        | some o => o.offset
        | none => 0
      match Fast.proofClaimFast? inst.constrs inst.numVars obj offset inst.names proofStr with
      | some c => return ("MISMATCH", 0, 0,
          s!"parser rejects ({oneLine e}), proofClaimFast? gives {repr c}")
      | none => return ("PARSE_PROOF", 0, 0, e)
  let n := proof.steps.size
  try
    let c ← runOneClaim name opbPath proofPath (fullEvery := fullEvery)
    return ("ACCEPT_SAME", n, n, s!"claim {repr c}")
  catch e =>
    let msg := toString e
    let tag := "both checkers reject step "
    if (msg.splitOn "MISMATCH").length == 1 && (msg.splitOn tag).length > 1 then
      match (afterLast msg tag).trimAscii.toString.toNat? with
      | none => return ("ERROR", n, 0, oneLine msg)
      | some k =>
        let obj : Objective := match inst.objective with
          | some o => o.terms
          | none => []
        let offset : Int := match inst.objective with
          | some o => o.offset
          | none => 0
        match Fast.proofClaimFast? inst.constrs inst.numVars obj offset inst.names proofStr with
        | some c => return ("MISMATCH", n, k + 1,
            s!"both loops reject step {k}, proofClaimFast? gives {repr c}")
        | none => return ("REJECT_SAME", n, k + 1, s!"step {k}")
    else
      return ("MISMATCH", n, 0, oneLine msg)

def main (args : List String) : IO UInt32 := do
  let some listPath := args.head? | do
    IO.eprintln "usage: difftest_corpora.lean LIST.tsv [FULL_EVERY] [name ...]"
    return 2
  let rest := args.drop 1
  let (fullEvery, only) := match rest.head?.bind String.toNat? with
    | some f => (f, rest.drop 1)
    | none => (1, rest)
  let dir := match (listPath.splitOn "/").dropLast with
    | [] => "."
    | ps => String.intercalate "/" ps
  let rows := ((← IO.FS.readFile listPath).splitOn "\n").filter fun r =>
    r.trimAscii.toString != "" && !r.startsWith "#"
  let mut mism := 0
  let mut count := 0
  let mut compared := 0
  for r in rows do
    let f := r.splitOn "\t"
    let (name, opb, pbp) ← match f with
      | [a, b, c] => pure (a, b, c)
      | _ => throw (IO.userError s!"bad row: {r}")
    if !only.isEmpty && !only.contains name then continue
    count := count + 1
    let t0 ← IO.monoMsNow
    let (outcome, steps, stepsCompared, detail) ←
      try runInstance name (resolve dir opb) (resolve dir pbp) fullEvery
      catch e => pure ("ERROR", 0, 0, oneLine (toString e))
    let t1 ← IO.monoMsNow
    if outcome == "MISMATCH" || outcome == "ERROR" then mism := mism + 1
    if outcome == "ACCEPT_SAME" || outcome == "REJECT_SAME" then compared := compared + 1
    IO.println s!"RESULT\t{name}\t{outcome}\t{steps}\t{stepsCompared}\t{t1 - t0}\t{oneLine detail}"
    (← IO.getStdout).flush
  IO.println s!"done: {count} instances, {compared} compared (ACCEPT_SAME or REJECT_SAME), \
    {mism} mismatches or errors, full db every {fullEvery} steps"
  if compared == 0 then IO.eprintln "no instance was compared"
  return (if mism == 0 && compared > 0 then 0 else 1)
