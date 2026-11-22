# P2 progress notes (OPB parser out of the trusted base)

Branch `p2spec` from 7a9a5f3. State: DONE (all milestones), not pushed.

## Milestones

1. DONE `PBCatcher/OPBSpec.lean` (370 lines): specification. §1 lexical 64 lines, §2 raw
   statements 111, §3 meaning and file-level statements 59, §4 variable table 40, §5 normal form 53,
   header and module doc 38. File-level statements `OPBUnsat`/`OPBSatisfiable`/`OPBBounds` mention
   only §1-§3.
2. DONE `PBCatcher/Tests/OPBSpec.lean`: spec reader agrees with `parseOPBNamed` on 68 edge cases,
   138 files, 3500 random/mutated files (no disagreement found).
3. DONE `PBCatcher/OPBSemantics.lean`: `normStmt_sat_iff`, `normObjective_value`, `varIndex_injOn`,
   `OPBDenotes.unsat/.satisfiable/.bounds/.claim`.
4. DONE `PBCatcher/OPBRefine.lean` (about 2700 lines): `parseOPBNamed_toOption`
   (`(parseOPBNamed s).toOption = opbSpec s`), `parseOPBNamed_denotes`, `parseOPBNamed_of_denotes`,
   `parseOPBNamed_unsat`, `parseOPBNamed_claim`. Parser change: only `private` removed from
   `byteAt`, `opbVarByte` and the `PBCatcher.OPB` helpers (no behavior change).
5. DONE audit entries (scripts/AxiomAudit.lean strictTheorems: 12 new, 19 total), full build
   (54 jobs, 89 Registered), Axioms.lean and AxiomsNeg.lean exit 0, difftest_opb fuzz 7 3000 10:
   0 failures.

## Next step (P3)

Single native check `parse + check` over the file text and the certificate text, theorem stated
with `OPBUnsat s` / `claimMeaning s c`; see the final report.
