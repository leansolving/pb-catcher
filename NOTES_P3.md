# P3 progress notes (tightened OPB specification, file-text theorems)

Branch `p3` from bcd8ea9. Not pushed.

## Baseline (bcd8ea9, laptop)

- `lake build`: 54 jobs, 89 Registered, 1 min 07 s.
- Parse time `parseOPBNamed`, generated 20 MB formulas (7 runs, min/median):
  `f20.opb` (x-names, 277,407 constraints) 262/270 ms; `f20n.opb` (one third named, two passes) 660/681 ms.
- Paley(101) `applications/timing.lean`: checkProofBoolFast 615, 614, 615 ms.

## Milestones

1. DONE Part A (tightened specification). `PBCatcher/OPBSpecCore.lean` (no imports, §1-§3),
   `OPBSpec.lean` §4-§5 on `File`; parser rejects `x0…` names (in `OPB.isVar`, `isZeroX`) and an
   objective that is not the first statement (in `OPB.stmt`); reference parser changed the same
   way; `OPBMinBounds`/`OPBMaxBounds` replace `OPBBounds`/`minValue`; proofs repaired
   (`stmtStepChk`, `foldlM_chk_init`), OPBRefine warnings 0. Full build 55 jobs, 89 Registered;
   Axioms.lean and AxiomsNeg.lean exit 0; difftest_opb fuzz 7 3000 10: 0 failures; all 138
   .opb files of the repository accepted by both parsers and the specification.
   Parse time old/new dylib on the same oleans, 3 alternating runs (laptop, load ~2):
   f20 min 262/269 ms, f20n min 656/670 ms (+2.7 %, +2.1 %), noise between runs about 5 %.
2. DONE Part B code (e08e892). `Reflect.lean`: `TextClaim`, `TextClaim.toClaim`,
   `Fast.checkOPBBoolFast`, `Fast.checkOPBClaimBoolFast` (precompiled). `ReflectText.lean`:
   `TextClaim.meaning`, `Fast.checkOPBBoolFast_sound`, `Fast.checkOPBClaimBoolFast_sound`
   (standard axioms only). `ReflectCmd.lean`: `veripb_reflect` (text form, option
   `pbcatcher.veripbReflect.maxOPBBytes`; since 0.8.0: the argument `(maxOPBBytes := n)`),
   `veripb_reflect_array` (old form). Tests: 93
   Registered (+4: three `_array` theorems and the limit test). Audit: fast entry points +2,
   strict theorems +2, AxiomsNeg controls n9, n10 and three positive controls; both exit 0.
3. B4 measurements (laptop, `lake env lean --load-dynlib … -o x.olean`, file with the import
   alone 0.48 s): text form 10 kB 0.49 s / 15 kB olean, 100 kB 0.47 s / 105 kB, 1 MB 0.50 s /
   1.0 MB, 10 MB 1.00 s / 10.0 MB; array form 10 kB 0.66 s / 156 kB, 100 kB 3.09 s / 1.37 MB
   (needs maxRecDepth), 1 MB and 10 MB exceed the default heartbeats.
   With maxHeartbeats 0: array 1 MB 361 s (IR compilation 332 s), 3.0 GB, olean 12.7 MB;
   array 10 MB fails (maximum recursion depth, also with maxRecDepth 1e6); text 100 MB
   7.7 s, 3.5 GB, olean 100 MB, kernel type checking 37 ms. Default limit set to 16,000,000
   bytes (776 of the 875 linear PB24 instances); above it the command refuses (no fallback).
4. DONE docs (README architecture, statement forms, trust base; module docs of Reflect,
   ReflectFast, ReflectCmd, OPBSpecCore). `isZeroX` tests byte k+1 first (one byte read less
   per x-literal). All 138 .opb files: old and new parser give identical results (repr hash,
   old and new dylib). Paley(101) 619/612/618 ms (before 615/614/615). Fuzz seeds 7 and 11:
   0 failures.
5. Final parse timing, old dylib (bcd8ea9) against final dylib, 5 alternating rounds of 7
   parses each, laptop load 3.5 to 5: sum of the per-round minima f20 1510 / 1525 ms
   (+1.0 %), f20n 3842 / 3831 ms (-0.3 %); best round f20 272 / 278, f20n 692 / 700 ms.
   Within the 3 % budget; the laptop noise between rounds is about 5 %, so a cluster
   measurement is the reliable confirmation.

