/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.FromVeriPB

/-!
Differential test of the certificate parser: `parseVeriPBProofWith` (reads the
input one token at a time) against `parseVeriPBProofWithRef` (builds the token
array `tokenize input` first, the parser before the change). Run from the
project root after `lake build`, with the precompiled library loaded (both
parsers then run as native code):

    lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib \
      --run applications/difftest_parse.lean LIST

(`.so` in place of `.dylib` on Linux.) `LIST` has one row `proof[<TAB>opb]`
per certificate (paths relative to the current directory; `-` or no `opb`:
no OPB file; empty lines and lines starting with `#` skipped). Each
certificate is checked with the variable table of its OPB file (`opb`, when
there is one and it parses) and with the empty table (`empty`):
- tokens: the tokens `scanToken` reads one after another are `tokenize input`;
- counts: `proofTokenStats input` is the token count and the largest `x<N>`
  index of `tokenize input` (as the reference computes them), and
  `firstXTokenAbove` finds the first token with the largest index;
- parse: both parsers accept with the same `numVars`, `names` and steps (each
  step compared by `reprStr`, for inputs above 4 MB by the hash of its
  `reprStr`), or both reject with the same message.
One line per check `RESULT<TAB>proof<TAB>table<TAB>outcome<TAB>steps<TAB>detail`
with outcome `SAME_OK`, `SAME_ERR` or `MISMATCH`, and one line
`TOKENS<TAB>proof<TAB>count<TAB>OK|MISMATCH` per certificate. Exit code 1 iff
any mismatch or the list has no certificate.
-/

open PBCatcher

/-- Opaque barriers between the two parses (the reference result is reduced
to its summary before the new parser runs). -/
@[noinline] def forceR (r : Except String VeriPBProof) : IO (Except String VeriPBProof) :=
  pure r

abbrev Summary := Except String (Nat × List (String × Nat) × Array String)

@[noinline] def forceS (s : Summary) : IO Summary := pure s

/-- The tokens read with `scanToken` agree with `tokenize s`. -/
def tokensAgree (s : String) (toks : Array String) : Bool := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  let mut idx := 0
  -- every token consumes at least one byte: at most `n + 1` rounds
  for _ in [0:n + 1] do
    match scanToken s i with
    | (some t, i') =>
      if h : idx < toks.size then
        if toks[idx] != t then return false
      else return false
      idx := idx + 1
      i := i'
    | (none, _) => return idx == toks.size
  return false

/-- The token count, the largest `x<N>` index and the first token with that
index, computed from the token array as `parseVeriPBProofWithRef` reads it. -/
def refStats (toks : Array String) : Nat × Option Nat := Id.run do
  let mut maxI : Option Nat := none
  for t in toks do
    let off := if byteAt t 0 == 126 then 1 else 0
    if byteAt t off == 120 then
      if let some i := canonXIndexAt? t off then
        maxI := some (match maxI with | some m => max m i | none => i)
  return (toks.size, maxI)

def firstRef (toks : Array String) (bound : Nat) : String := Id.run do
  for t in toks do
    let off := if byteAt t 0 == 126 then 1 else 0
    if byteAt t off == 120 then
      if let some i := canonXIndexAt? t off then
        if i ≥ bound then return t
  return ""

/-- Per-step keys: the `reprStr` of each step, or its hash for large inputs. -/
def stepKeys (exact : Bool) (p : VeriPBProof) : Array String :=
  p.steps.map fun st => if exact then reprStr st else toString (hash (reprStr st))

def oneLine (s : String) : String := String.intercalate "\\n" (s.splitOn "\n")

def compareParse (proof table : String) (vt : VarTable) (input : String) : IO Bool := do
  let exact := input.utf8ByteSize ≤ 4 * 1024 * 1024
  -- the reference first; only its summary is kept while the new parser runs
  let rRef ← forceR (parseVeriPBProofWithRef vt input)
  let sRef ← forceS (rRef.map fun p => (p.numVars, p.names, stepKeys exact p))
  let rNew ← forceR (parseVeriPBProofWith vt input)
  let sNew ← forceS (rNew.map fun p => (p.numVars, p.names, stepKeys exact p))
  let (outcome, steps, detail, good) : String × Nat × String × Bool :=
    match sNew, sRef with
    | .ok (nv, nm, ks), .ok (nv', nm', ks') =>
      if nv != nv' then ("MISMATCH", ks.size, s!"numVars {nv} vs {nv'}", false)
      else if nm != nm' then ("MISMATCH", ks.size, "names differ", false)
      else if ks.size != ks'.size then
        ("MISMATCH", ks.size, s!"step count {ks.size} vs {ks'.size}", false)
      else match (List.range ks.size).find? (fun i => ks[i]! != ks'[i]!) with
        | some i => ("MISMATCH", ks.size, s!"first different step {i}", false)
        | none => ("SAME_OK", ks.size, s!"numVars {nv}", true)
    | .error e, .error e' =>
      if e == e' then ("SAME_ERR", 0, oneLine e, true)
      else ("MISMATCH", 0, s!"messages differ: new '{oneLine e}' ref '{oneLine e'}'", false)
    | .ok _, .error e' => ("MISMATCH", 0, s!"new accepts, ref rejects: {oneLine e'}", false)
    | .error e, .ok _ => ("MISMATCH", 0, s!"new rejects: {oneLine e}, ref accepts", false)
  IO.println s!"RESULT\t{proof}\t{table}\t{outcome}\t{steps}\t{detail}"
  (← IO.getStdout).flush
  return good

/-- Same result (or same error message) of both parsers on `input`. -/
def sameOn (vt : VarTable) (input : String) : Bool :=
  match parseVeriPBProofWith vt input, parseVeriPBProofWithRef vt input with
  | .ok p, .ok q => p.numVars == q.numVars && p.names == q.names &&
      stepKeys true p == stepKeys true q
  | .error e, .error e' => e == e'
  | _, _ => false

/-- Mutants of `input` (at most 1 MB): the prefix before byte `k` and the input
without byte `k`, for 15 evenly spaced `k` (skipping non-ASCII bytes, so that
both mutants are valid UTF-8). Returns the number of mutants, of rejected
ones, and the first `k` with a difference. -/
def mutants (vt : VarTable) (input : String) : Nat × Nat × Option Nat := Id.run do
  let n := input.utf8ByteSize
  let mut cnt := 0
  let mut rej := 0
  for i in [1:16] do
    let k := i * n / 16
    if k == 0 || k ≥ n || byteAt input k ≥ 128 then continue
    let pre := String.Pos.Raw.extract input ⟨0⟩ ⟨k⟩
    let del := pre ++ String.Pos.Raw.extract input ⟨k + 1⟩ ⟨n⟩
    for m in [pre, del] do
      cnt := cnt + 1
      if (parseVeriPBProofWith vt m).toBool == false then rej := rej + 1
      if !sameOn vt m then return (cnt, rej, some k)
  return (cnt, rej, none)

def runRow (proof opb : String) (withMutants : Bool) : IO Bool := do
  let input ← IO.FS.readFile proof
  -- tokens and counts
  let toks := tokenize input
  let tokOk := tokensAgree input toks
  let (cnt, maxI) := refStats toks
  let statsOk := proofTokenStats input == (cnt, maxI) &&
    (match maxI with
     | some m => firstXTokenAbove input m == firstRef toks m
     | none => firstXTokenAbove input 0 == "")
  let good0 := tokOk && statsOk
  IO.println s!"TOKENS\t{proof}\t{cnt}\t{if good0 then "OK" else
    s!"MISMATCH tokens {tokOk} counts {statsOk}"}"
  let mut good := good0
  let mut vtMut : VarTable := {}
  if opb != "-" && opb != "" then
    match parseOPBNamed (← IO.FS.readFile opb) with
    | .ok inst =>
      vtMut := VarTable.ofList inst.names inst.numVars
      good := (← compareParse proof "opb" vtMut input) && good
    | .error e => IO.println s!"RESULT\t{proof}\topb\tOPB_ERR\t0\t{oneLine e}"
  good := (← compareParse proof "empty" {} input) && good
  if withMutants && input.utf8ByteSize ≤ 1024 * 1024 then
    let (cnt, rej, bad) := mutants vtMut input
    match bad with
    | none => IO.println s!"MUTANTS\t{proof}\t{cnt}\t{rej} rejected\tSAME"
    | some k =>
      IO.println s!"MUTANTS\t{proof}\t{cnt}\t{rej} rejected\tMISMATCH at byte {k}"
      good := false
  return good

def main (args : List String) : IO UInt32 := do
  match args with
  | listPath :: rest =>
    let withMutants := rest.contains "mutants"
    let rows := ((← IO.FS.readFile listPath).splitOn "\n").filter
      fun r => r != "" && !r.startsWith "#"
    let mut bad := 0
    for r in rows do
      let (proof, opb) := match r.splitOn "\t" with
        | [p] => (p, "-")
        | p :: o :: _ => (p, o)
        | [] => ("", "-")
      if !(← runRow proof opb withMutants) then bad := bad + 1
    IO.println s!"SUMMARY\t{rows.length} certificates\t{bad} with a mismatch"
    if rows.isEmpty then IO.eprintln "no certificate in the list"
    return if bad == 0 && !rows.isEmpty then 0 else 1
  | _ =>
    IO.eprintln "usage: difftest_parse.lean LIST [mutants]"
    return 2
