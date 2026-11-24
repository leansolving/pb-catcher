/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.FromVeriPB

/-!
# Normalizer exactness test

`PBCatcher.normalizeConstr` is the verified normalizer (List-based, used by the
soundness proofs). In compiled code it is replaced, through the `@[csimp]`
rule `NormRefine.normalizeConstr_eq_fast`, by
`PBCatcher.normalizeConstrFast`, which calls `PBCatcher.normalizeArrays`, and
the fast reflection checker calls `normalizeArrays` directly. The runtime
replacement is proved equal to the verified definition
(`NormRefine.normalizeConstrFast_eq`), including the order of the resulting
terms (term order is observable: RUP hint combination picks the first
complementary pair in accumulator order); this test is kept as a regression
test.

This test compares `normalizeArrays` and its general fallback
`normalizeArraysGeneral` against a verbatim copy of `normalizeConstr`
(copied so that the comparison does not go through the runtime replacement)
on random constraints with duplicate literals, both polarities, zero
coefficients and small degrees, which exercises the one-pass fast path, the
blocked-pair fallback, and the interplay of cancellation and merging.
`runSparse` does the same over a large variable range (indices below 10^6,
up to 600 terms), where `normalizeArrays` renames the literal codes densely,
and on variable indices spaced `2^32` and `2^40` apart.

The sparse runs need the precompiled checker library. `lake build` loads it
when it elaborates this file. Run by hand without
`--load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib`, the file
is interpreted and takes more than 15 minutes.
-/

namespace PBCatcher.Tests.Normalize

open Sat.PB

/-! ### Verbatim reference copy of `PBCatcher.normalizeConstr` -/

def normalizeConstrRef (c : Sat.PB.Constr) : Sat.PB.Constr :=
  let rec go (fuel : Nat) (terms : List Sat.PB.Term) (degree : Nat) : Sat.PB.Constr :=
    match fuel with
    | 0 => ⟨terms, degree⟩
    | n + 1 =>
      match PBCatcher.findZeroIdx terms with
      | some idx =>
        let pre := terms.take idx
        let post := terms.drop (idx + 1)
        go n (pre ++ post) degree
      | none =>
        match PBCatcher.findValidCompPairIdx terms degree with
        | some (i, j) =>
          if hi : i < terms.length then
            if hj : j < terms.length then
              if _hij : i < j then
                if _hlit : terms[j].2 == terms[i].2.negate then
                  if _hle : min terms[i].1 terms[j].1 ≤ degree then
                    let pre := terms.take i
                    let mid := (terms.drop (i + 1)).take (j - i - 1)
                    let post := terms.drop (j + 1)
                    go n (pre ++ (terms[i].1 - min terms[i].1 terms[j].1,
                            terms[i].2) :: mid ++
                          (terms[j].1 - min terms[i].1 terms[j].1,
                            terms[i].2.negate) :: post)
                      (degree - min terms[i].1 terms[j].1)
                  else ⟨terms, degree⟩
                else ⟨terms, degree⟩
              else ⟨terms, degree⟩
            else ⟨terms, degree⟩
          else ⟨terms, degree⟩
        | none =>
          match PBCatcher.findLikeTermIdx terms with
          | some (i, j) =>
            if hi : i < terms.length then
              if hj : j < terms.length then
                if _hij : i < j then
                  if _hlit : terms[j].2 == terms[i].2 then
                    let pre := terms.take i
                    let mid := (terms.drop (i + 1)).take (j - i - 1)
                    let post := terms.drop (j + 1)
                    go n (pre ++ (terms[i].1 + terms[j].1,
                            terms[i].2) :: mid ++ post) degree
                  else ⟨terms, degree⟩
                else ⟨terms, degree⟩
              else ⟨terms, degree⟩
            else ⟨terms, degree⟩
          | none => ⟨terms, degree⟩
  go (PBCatcher.normFuel c.terms.length) c.terms c.degree

/-! ### Random constraints -/

structure Rng where
  s : UInt64

def Rng.below (r : Rng) (k : Nat) : Nat × Rng :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  (((s >>> 33).toNat) % k, ⟨s⟩)

/-- Random constraint with up to `maxLen` terms over `nv` variables,
coefficients in `[0, maxC]`, degree in `[0, maxD]`. -/
def randConstr (r : Rng) (nv maxC maxD maxLen : Nat) : Constr × Rng := Id.run do
  let mut r := r
  let (len, r1) := r.below (maxLen + 1); r := r1
  let mut terms : List Term := []
  for _ in [:len] do
    let (v, r2) := r.below nv; r := r2
    let (sgn, r3) := r.below 2; r := r3
    let (a, r4) := r.below (maxC + 1); r := r4
    terms := (a, if sgn == 0 then .pos v else .neg v) :: terms
  let (d, r5) := r.below (maxD + 1); r := r5
  return (⟨terms, d⟩, r)

def eqConstr (a b : Constr) : Bool :=
  a.degree == b.degree && a.terms.length == b.terms.length &&
    (a.terms.zip b.terms).all fun ((c1, l1), (c2, l2)) => c1 == c2 && l1 == l2

/-- Run an array normalizer on a `Constr` through the literal encoding. -/
def viaArrays (f : Array Nat → Array Nat → Nat → Array Nat × Array Nat × Nat)
    (c : Constr) : Constr :=
  let ts := c.terms.toArray
  let (cs, ls, d) := f (ts.map (·.1)) (ts.map (PBCatcher.litCode ·.2)) c.degree
  ⟨(List.range cs.size).map fun i => (cs[i]!, PBCatcher.litOfCode ls[i]!), d⟩

def runTests (seed : UInt64) (count nv maxC maxD maxLen : Nat) : IO Unit := do
  let mut r : Rng := ⟨seed⟩
  for _ in [:count] do
    let (c, r') := randConstr r nv maxC maxD maxLen
    r := r'
    let expected := normalizeConstrRef c
    let fast := viaArrays PBCatcher.normalizeArrays c
    let general := viaArrays PBCatcher.normalizeArraysGeneral c
    if !eqConstr expected fast then
      throw <| IO.userError
        s!"normalizeArrays mismatch on {repr c}: expected {repr expected}, got {repr fast}"
    if !eqConstr expected general then
      throw <| IO.userError
        s!"normalizeArraysGeneral mismatch on {repr c}: \
          expected {repr expected}, got {repr general}"
  IO.println s!"normalizer exactness: seed {seed}, {count} random constraints OK"

/-- Random constraint over a large variable range (indices below `nv`) with
`1..maxLen` terms: fresh random variables, then up to `maxRep` positions that
repeat the variable of an earlier position (same or opposite polarity, so
duplicates and complementary pairs), zero coefficients with probability
`1/zeroOdds`, and a degree that is small (`0..3`, which blocks cancellations)
or large. The literal codes are sparse for every length, so
`normalizeArraysCore` takes its renaming path. -/
def randSparse (r : Rng) (nv maxLen maxRep zeroOdds : Nat) : Constr × Rng := Id.run do
  let mut r := r
  let (len0, r1) := r.below maxLen; r := r1
  let len := len0 + 1
  let mut vs : Array Nat := Array.mkEmpty len
  let mut terms : Array Term := Array.mkEmpty len
  for _ in [:len] do
    let (v, r2) := r.below nv; r := r2
    let (sgn, r3) := r.below 2; r := r3
    let (z, r4) := r.below zeroOdds; r := r4
    let (a, r5) := r.below 20; r := r5
    vs := vs.push v
    terms := terms.push (if z == 0 then 0 else a + 1, if sgn == 0 then .pos v else .neg v)
  let (nrep, r6) := r.below (maxRep + 1); r := r6
  for _ in [:nrep] do
    let (i, r7) := r.below len; r := r7
    let (j, r8) := r.below len; r := r8
    let (sgn, r9) := r.below 2; r := r9
    let v := vs[j]!
    terms := terms.set! i (terms[i]!.1, if sgn == 0 then .pos v else .neg v)
  let (big, r10) := r.below 2; r := r10
  let (d, r11) := r.below (if big == 0 then 4 else 10 * len + 1); r := r11
  return (⟨terms.toList, d⟩, r)

/-- Multiply every variable index of `c` by `k` (spaced variable indices). -/
def stretch (k : Nat) (c : Constr) : Constr :=
  ⟨c.terms.map fun (a, l) =>
    (a, match l with | .pos v => .pos (k * v) | .neg v => .neg (k * v)), c.degree⟩

/-- `runTests` on `randSparse` constraints (the array normalizer only; the
general fallback is cubic in the length in the worst case). With `stride`,
the variable indices are multiplied by `stride` (before the hash of the
renaming table mixed the high bits, indices spaced `2^32` apart all
collided). -/
def runSparse (seed : UInt64) (count nv maxLen maxRep zeroOdds : Nat) (stride : Nat := 1) :
    IO Unit := do
  let mut r : Rng := ⟨seed⟩
  for _ in [:count] do
    let (c0, r') := randSparse r nv maxLen maxRep zeroOdds
    let c := if stride == 1 then c0 else stretch stride c0
    r := r'
    let expected := normalizeConstrRef c
    let fast := viaArrays PBCatcher.normalizeArrays c
    if !eqConstr expected fast then
      throw <| IO.userError
        s!"normalizeArrays mismatch (sparse codes) on {repr c}: expected {repr expected}, \
          got {repr fast}"
  IO.println s!"normalizer exactness, sparse codes: seed {seed}, {count} random constraints \
    of 1..{maxLen} terms over {nv} variables (stride {stride}) OK"

end PBCatcher.Tests.Normalize

open PBCatcher.Tests.Normalize in
#eval show IO Unit from do
  runTests 1 5000 2 4 6 8
  runTests 2 5000 3 3 3 10
  runTests 3 5000 1 5 4 6
  runTests 4 2500 5 6 20 12
  runTests 5 2500 4 2 1 8
  -- sparse literal codes exercise the guard that routes to the general path
  runTests 6 2500 40 3 4 5
  -- large variable range: the renaming path (scan renaming below
  -- `renScanMaxLen` terms, hash table from there), many repeated variables
  -- in short constraints
  runSparse 7 20000 1000000 40 30 8
  -- short sparse constraints (1..31 terms, scan renaming) with duplicates
  -- and complementary pairs, few and many
  runSparse 13 40000 1000000 31 4 8
  runSparse 14 40000 1000000 31 30 6
  runSparse 8 5000 1000000 150 60 10
  runSparse 9 800 1000000 600 25 20
  runSparse 10 150 1000000 600 400 20
  -- variable indices spaced 2^32 and 2^40 apart (hash table collisions)
  runSparse 11 300 2000 300 60 10 (2 ^ 32)
  runSparse 12 300 2000 300 60 10 (2 ^ 40)
