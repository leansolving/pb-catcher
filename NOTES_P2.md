# P2 progress notes (OPB parser out of the trusted base)

Branch `p2spec` from 7a9a5f3.

## Milestones

1. DONE `PBCatcher/OPBSpec.lean`: specification (lexical, raw statements, meaning, variable table,
   normal form, `OPBDenotes`, file-level meanings `OPBUnsat`/`OPBSatisfiable`/`OPBBounds`).
2. DONE `PBCatcher/Tests/OPBSpec.lean`: spec reader agrees with `parseOPBNamed` on 68 edge cases,
   138 files, 3500 random/mutated files (no disagreement found).
3. DONE `PBCatcher/OPBSemantics.lean`: `normStmt_sat_iff`, `normObjective_value`, `varIndex_injOn`,
   `OPBDenotes.unsat/.satisfiable/.bounds/.claim`.
4. TODO `PBCatcher/OPBRefine.lean`: `parseOPBNamed s = .ok I → OPBDenotes s I` (and completeness).
   Plan: remove `private` from the OPB helpers; byte list `B s = s.toList.flatMap utf8EncodeChar`;
   scanning lemmas as takeWhile on `B`; lift to chars (predicates constant on bytes >= 128);
   `Reads` relation between readTok and `tokens`; statement level with reference state; lines.
5. TODO axiom audit entries, final checks, report.
