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

