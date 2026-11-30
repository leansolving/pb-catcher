# pb-catcher: VeriPB Proof Certificates for Lean 4

[![CI](https://github.com/leansolving/pb-catcher/actions/workflows/ci.yml/badge.svg)](https://github.com/leansolving/pb-catcher/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)

**pb-catcher** provides verified pseudo-Boolean proof checking in Lean 4. Reads [VeriPB](https://gitlab.com/MIAOresearch/software/VeriPB) kernel-format proofs and produces Lean theorems, analogous to `Std.Tactic.BVDecide` (LRAT) but for pseudo-Boolean reasoning. VeriPB's kernel format is the fully-elaborated proof format produced by `veripb --elaborate`, in which every inference step is made explicit. Standalone Lean 4 project with no Mathlib dependency.

**Paper:** S. Szeider. *PBLean: Pseudo-Boolean Proof Certificates for Lean 4.* [arXiv:2602.08692](https://arxiv.org/abs/2602.08692), 2026. The tool was called PBLean until v0.6.0; it is part of the catcher family with [lrat-catcher](https://github.com/leansolving/lrat-catcher) and [count-catcher](https://github.com/leansolving/count-catcher).

## Architecture

Kernel, checker and refinement layers, with the theorem-producing commands on top:

| Layer | File | Description |
|-------|------|-------------|
| Kernel | `PBCatcher/PseudoBoolean.lean` | PB constraint types, evaluation, soundness lemmas |
| Kernel | `PBCatcher/Dominance.lean` | Order semantics and soundness theorems of the dominance rule |
| Metaprogram | `PBCatcher/FromVeriPB.lean` | Parser, normalization, `Expr`-level proof construction |
| Reflection | `PBCatcher/ReflectCheck.lean` | Verified checker definitions (pol, RUP, redundance, dominance and order goals) |
| Reflection | `PBCatcher/ReflectFast.lean` | Runtime implementation of the checker (`Fast.checkProofBoolFast`, `Fast.checkProofClaimBoolFast`), the code that native evaluation runs |
| Reflection | `PBCatcher/Reflect.lean` | Verified checker `checkProofBool`, `proofClaim?` (step loop), soundness proofs, `Expr` builders |
| Refinement | `PBCatcher/{ReflectFastRefine,NormalizeRefine,NormalizeFRefine,FConstrRefine,IndexRefine,StepRefine}.lean` | Proofs that the runtime implementation equals the verified checker (`StepRefine.checkProofBoolFast_eq`, `StepRefine.proofClaimFast?_eq`, `StepRefine.checkProofClaimBoolFast_eq`, `NormRefine.normalizeConstrFast_eq`) |
| Specification | `PBCatcher/OPBSpecCore.lean` | Trusted meaning of an OPB text (no imports): lexical layer, statements, `OPBUnsat`, `OPBSatisfiable`, `OPBMinBounds`, `OPBMaxBounds` |
| OPB proofs | `PBCatcher/{OPBSpec,OPBSemantics,OPBRefine}.lean` | Variable table and normal form; the normal form keeps the meaning; the byte-level OPB parser computes the specification (`OPBRefine.parseOPBNamed_toOption`) |
| Commands | `PBCatcher/ReflectText.lean`, `PBCatcher/ReflectCmd.lean` | `veripb_reflect` (theorems about the OPB text), `veripb_reflect_array`, `mkFormulaUnsatProof`, `mkClaimProof`: native evaluation of the runtime checker, linked to the verified one in the proof term |

Verification uses reflection: a Boolean checker with a proved soundness theorem, executed as compiled native code via `Lean.Meta.nativeEqTrue` (the mechanism behind `native_decide`; same trade-off as `bv_decide`). The verified checker is written over lists for provability. Each reflection-command check introduces one evaluation axiom about the fast checker: it states that the array-based fast checker `Fast.checkProofBoolFast` (or `Fast.checkProofClaimBoolFast`) accepts, that is, it is about the function that is compiled and run, under its own name. A final theorem may depend on several evaluation axioms, one for each checker run it uses. The witness checks of the applications (the Paley independent-set witnesses, the Schur, Ramsey and van der Waerden witnesses, and the equitable 5-coloring of K_{3,3,1}) and the exhaustive search that rules out equitable colorings of K_{3,3,1} with at most 3 colors are evaluated by the Lean kernel (`decide`, `decide +kernel`) and depend only on standard axioms, so the only native evaluation is the checker run. The proof term rewrites this axiom with the kernel-checked equality `StepRefine.checkProofBoolFast_eq` (or `StepRefine.checkProofClaimBoolFast_eq`) to the statement that the verified checker accepts, and concludes with its soundness theorem, so the Lean kernel checks the link between the two checkers in every produced theorem. Trusted: the Lean compiler, the runtime and the core-library primitives (including the `implemented_by`/`extern` code of the core library). The proof parser, which both checkers share, is not verified: its `partial` functions are opaque to the logic, and soundness holds for every parser output. The generic `veripb_reflect` states its theorem about the text of the OPB file with the predicates of `PBCatcher/OPBSpecCore.lean`, the trusted specification of the OPB dialect (159 code lines, no imports); the byte-level OPB parser is proved to compute that specification (`OPBRefine.parseOPBNamed_toOption`), and the theorem's proof is one native evaluation of `Fast.checkOPBBoolFast` (or `Fast.checkOPBClaimBoolFast`), which parse the text and run the fast checker, together with the kernel-checked soundness theorem `Fast.checkOPBBoolFast_sound` (or `Fast.checkOPBClaimBoolFast_sound`). The application commands state theorems about Lean encoding terms. The compiled fast code calls the verified normalizer `normalizeConstr`, which compiled code runs as the array normalizer `normalizeConstrFast` through the `@[csimp]` rule `NormRefine.normalizeConstr_eq_fast`: Lean accepts a `@[csimp]` rule for any constant of type `@f = @g`; the audit's shape check rejects unlisted or non-theorem replacement candidates, and the kernel replay `scripts/replay.sh` rejects a stored theorem that the kernel does not accept. The project has seven `@[csimp]` rules, all in the audit's strict list: this one and six tail-recursive runtime forms of recursive definitions (`Reflect.mkDBRec_eq_tr`, `Sat.PB.evalSum_eq_tr`, `Sat.PB.coeffSumR_eq_tr`, `Sat.PB.substConstSum_eq_tr`, `Sat.PB.substRemainingTerms_eq_tr`, `Reflect.impCostSum_eq_tr`). No project-level `@[implemented_by]` remains other than constructor-index functions `T.ctorIdx` of the form that Lean generates for inductive types (the audit checks each against the generator's terms), and no `@[extern]`. The verified checker `checkProofBool`, when called directly as in the differential tests, runs with the same proved replacement. The differential tests remain as regression tests: `Tests/Normalize.lean` and `Tests/FastConstr.lean` compare the runtime operations against verbatim copies of the verified definitions on random inputs, and `Tests/Differential.lean` (and `applications/difftest.lean` for the large proofs) runs both checkers side by side and requires identical constraint databases after every proof step. `Tests/OPBParse.lean` (and `applications/difftest_opb.lean` for large formulas) compares the byte-level OPB parser with the earlier string-based parser, kept as `parseOPBNamedRef`, on every OPB file of the repository, on edge cases and on random formulas and mutations.

Downstream projects that produce `formulaUnsat` theorems from their own encodings can call `PBCatcher.Reflect.mkFormulaUnsatProof` to build the reflection bridge term instead of assembling it by hand; it is in `PBCatcher.ReflectCmd` (import that module or `PBCatcher`).

`veripb_reflect name "f.opb" "p.pbp"` registers a theorem about the text of the OPB file (a string literal `s` in the statement) that matches the proof's conclusion: `OPBUnsat s` for `conclusion UNSAT`, `OPBSatisfiable s` for `conclusion SAT`, and for `conclusion BOUNDS lb : id ub` the bounds on the objective as written: `OPBMinBounds s lb ub` for `min: f` (every solution has `f ≥ lb`, some solution has `f ≤ ub`) and `OPBMaxBounds s (−ub) (−lb)` for `max: f` (every solution has `f ≤ −lb`, some solution has `f ≥ −ub`; VeriPB's bounds are on `−f`); `none` stands for `INF`. A BOUNDS conclusion about a file without an objective is refused. The OPB dialect is that of VeriPB 3 restricted to canonical `x`-names (`x0`, `x01` are rejected, since a competition-format reader would read `x01` as `x1`) and to at most one objective, as the first statement; `PBCatcher/OPBSpecCore.lean` lists the differences from the general and the competition OPB format. The text is part of the statement and of the `.olean`: files above 16,000,000 bytes are refused; pass a larger limit with the optional trailing argument `(maxOPBBytes := n)`, as in `veripb_reflect name "f.opb" "p.pbp" (maxOPBBytes := 20000000)`, or use `veripb_reflect_array`. `veripb_reflect_array` (the statement form of `veripb_reflect` before 0.8.0) states the theorem about the parsed constraint array: `formulaUnsat F`, `formulaSatisfiable F` or `formulaBounds F obj offset lb ub` with the normalized min-form objective `objVal obj v + offset` (for `max: f` about `−f`); `formulaBounds_optimum` turns equal bounds into the optimum. The conclusion must close the proof as in VeriPB and CakePB: the only `output` line (`output NONE ;`, or an output claim `output DERIVABLE|EQUISATISFIABLE|EQUIOPTIMAL FILE ;` accepted under CakePB's bound-side conditions; the claim about the output formula is not certified, and the message says so), then the only `conclusion` line, then the end line.

## Supported VeriPB rules

`pol` (polynomial arithmetic: `+`, `*`, `d`, `s`, `w` weakening, `-`, `c` division in variable form, `n`/`m` mixed-integer rounding), `rup` (reverse unit propagation), `ia` (implication), `pbc`/`subproof`/`qed` (proof by contradiction), `red` (redundance-based strengthening with explicit subproofs and proof goals), `deld`/`delc` (deletion, including checked core deletion `delc id : witness : subproof`), `core`, `strengthening_to_core`, `sol`/`soli`/`obji` (solution logging and objective-improvement assertions), `eobj`/`obju new|diff` (objective equality and objective updates with core-only subproofs), `f` (formula size), `output NONE` and `output DERIVABLE/EQUISATISFIABLE/EQUIOPTIMAL FILE` (accepted as footers under CakePB's bound-side preconditions; the claim about the output formula itself is not certified, the registered theorem is the conclusion's), `conclusion UNSAT/SAT/BOUNDS/NONE`, `def_order` (spec, transitivity and reflexivity proofs checked, with CakePB's fresh-variable conditions), `load_order`, `dom` (dominance-based strengthening under a loaded order, with `scope leq`/`scope geq` blocks and CakePB's fresh-variable conditions), and `red`, checked `delc` and `obju` while an order is loaded (`red` and checked `delc` with the order goals, `scope leq` and CakePB's fresh-variable conditions). Parsed but rejected by the checker: `output ... IMPLICIT/PERMUTATION/CONSTRAINTS`.

Known differences to VeriPB 3 and CakePB. pb-catcher follows CakePB against VeriPB on the formula line and on `rup`: the formula line `f N ;` must directly follow the header and occur nowhere else, as in CakePB (VeriPB 3.0.2 treats the line as optional and compares N with the current number of constraints, which directly after the header is the number of input constraints), and in the reflection commands N must equal the number of input constraints (the explicit `veripb_proof` route ignores N; CakePB does not check N); `rup C : hints` is checked in one pass over the hints in order, with the negated target only through an explicit `~`, as CakePB checks it (VeriPB repeats passes over the hints until nothing propagates and propagates the negated target first in every check, so it accepts some hint orders that pb-catcher rejects). pb-catcher rejects some proofs that VeriPB and CakePB accept: all `rup` hint ids are resolved before propagation, so an unknown id after the conflicting hint rejects the step; `dom` follows CakePB: it needs a loaded order, its core, order and objective goals need a proof or a syntactic discharge, and its strict goal needs an explicit `proofgoal` outside any scope or in `scope geq` (VeriPB autoproves missing goals and accepts `dom` without an order); under a loaded order `red` and checked `delc` need their order goals (unless the witness maps no variable of the loaded literals) and their objective goal proved or syntactically discharged (VeriPB autoproves them), and a plain `delc` needs every constraint in the core (CakePB; VeriPB accepts); under `strengthening_to_core`, every constraint joins the core at `on`, and the `red` goals of core constraints need a proof or a syntactic discharge (CakePB; VeriPB only sets a flag and autoproves missing goals); a proof of an order goal or an objective goal whose id has a leading zero (`#01`) does not count, while the strict goal of `dom` and the numbered database and core goals match such an id by its number (`#02`, `07`) (CakePB accepts all of them, VeriPB 3.0.2 rejects them as a syntax error); a witness that maps a variable twice to different targets is rejected (both references use the last entry); `scope leq` in a `red` without a loaded order is rejected (CakePB accepts it with no premises); `scope geq` in a `red` is rejected, as by CakePB (VeriPB 3.0.2 accepts an empty `scope geq` there); the order's aux variables must not occur in the database, the constraint, the objective or the witness image at every `dom`, and at a `red` or checked `delc` that uses a scope or touches the loaded literals and does not close with `qed : id` (CakePB; VeriPB checks none of these conditions and accepts such proofs); a `def_order` without a reflexivity block is rejected (CakePB; VeriPB accepts it when every reflexivity goal is trivial), and so are `load_order ;` with no order loaded, a `spec` block with a step other than `red`, and transitivity fresh variables that overlap the order's variables (all CakePB; VeriPB accepts); an `obju` without `: subproof`, with a closing `qed : id`, or with an unproved non-trivial goal is rejected (VeriPB autoproves such goals, CakePB rejects them). An OPB objective without terms counts as absent, so `obji`/`eobj`/`obju` on it are rejected (both references accept), and an objective without terms, also one that `obju` reduced to a constant, has no objective goal in `red` and `dom`: a `proofgoal` for `#k+2` (`#2` without an order) is then rejected (CakePB has the goal, trivially true). Output claims `output G FILE` are accepted without the output formula when the bound-side conditions hold (CakePB rejects `EQUISATISFIABLE`/`EQUIOPTIMAL` without the file); `sol : v` on an instance without objective is accepted with `v = 0` (CakePB; VeriPB rejects). `sol` reads its literals as a complete assignment with every unlisted variable false, as CakePB does, while VeriPB first extends them by unit propagation: `sol ~x1 ;` for the formula `x2 >= 1` alone is rejected (VeriPB 3.0.1 and 3.0.2 accept it); the assignment that VeriPB's elaboration writes is accepted. A certificate that names a variable `x<N>` with N greater than the number of OPB variables plus the number of tokens of the certificate is rejected (VeriPB and CakePB accept it). A `red` step without `: subproof` takes two constraint ids in pb-catcher (the negated constraint, then the constraint) and one in VeriPB, so the ids of later constraints differ by one. pb-catcher accepts some proofs that VeriPB rejects, without losing soundness: a negative degree is clamped to 0, which gives a stronger constraint; a `sol` that lists a variable with both signs (`sol x1 x2 ~x1 ;`) is accepted, as CakePB does (VeriPB 3.0.2 rejects the solution as conflicting in itself); `pol` accepts a multiplication by 0 (`0 *`), as CakePB does (VeriPB 3.0.2 reports a syntax error; `applications/eqcoloring/k331_4_kernel.pbp` uses it in line 388); and checked deletion under strengthening-to-core does not require an empty witness (CakePB accepts this too). pb-catcher also accepts some proofs that CakePB rejects and VeriPB accepts, without losing soundness: a database goal of `red` or a core goal of `dom` may be discharged by equality with any proved goal of compatible scope, also one whose own goal CakePB skips as trivial. pb-catcher accepts a `deld` step inside a subproof, also of a constraint older than the subproof; the deletion lasts until the end of the enclosing subproof, proof goal or scope, which then derives its contradiction from fewer constraints, so soundness is not affected. VeriPB 3.0.2 refuses `deld` in a subproof, and CakePB refuses the deletion of a constraint older than the subproof. Conclusions follow CakePB: an upper bound above the best solution value and `conclusion SAT`/`UNSAT` on an instance with an objective are accepted (VeriPB rejects them), and the lower bound of `conclusion BOUNDS` needs its hint `lb : id`, whose constraint must imply the bound even when the database contains a contradiction elsewhere (VeriPB searches the database); a lower bound without the hint is parsed, and the conclusion is then rejected (CakePB rejects it at parse time). `conclusion UNSAT` after a logged solution is rejected, as by both references. `conclusion SAT : ;` is read as the all-false assignment, as CakePB does; VeriPB reads it as no hint (likewise an upper bound `ub : ;`).

In `veripb_reflect`, `rup C : hints` is checked by verified PB unit propagation as CakePB checks it: one pass over the hints in order, the negated target through an explicit `~`. The Expr-level `veripb_proof` path keeps its addition-based certificate.

## Application modules

Each module provides a trusted PB encoding and soundness theorems for a combinatorial problem. The `applications/` directory contains the corresponding OPB encodings and VeriPB kernel proofs, loaded at elaboration time. Naming convention: `Paley_97.opb` (encoding) and `Paley_97_kernel.pbp` (kernel proof).

**Independent set** (`IndependentSet.lean`) — Independence number of Paley graphs for all primes p ≡ 1 (mod 4) from 13 to 101. (Paley(5) is the 5-cycle, with α = 2; it is omitted as trivial.)
```lean
theorem paley13_alpha  : independenceNumber (paley 13)  3
theorem paley17_alpha  : independenceNumber (paley 17)  3
theorem paley29_alpha  : independenceNumber (paley 29)  4
theorem paley37_alpha  : independenceNumber (paley 37)  4
theorem paley41_alpha  : independenceNumber (paley 41)  5
theorem paley53_alpha  : independenceNumber (paley 53)  5
theorem paley61_alpha  : independenceNumber (paley 61)  5
theorem paley73_alpha  : independenceNumber (paley 73)  5
theorem paley89_alpha  : independenceNumber (paley 89)  5
theorem paley97_alpha  : independenceNumber (paley 97)  6
theorem paley101_alpha : independenceNumber (paley 101) 5
```

The same eleven independence numbers are also proved from one *optimization* proof each (`independent_set_opt_reflect`, namespace `PaleyOptShowcase`): RoundingSat minimizes `-1 x1 ... -1 xp` over the edge constraints and its elaborated proof ends with `conclusion BOUNDS -k : id -k : solution`, which the bridge theorem `independenceNumber_of_bounds` turns into `independenceNumber (paley p) k`, both directions from a single certificate (the decision route above needs an UNSAT proof plus a witness, which the Lean kernel checks). All eleven took about 13 s together in v0.7.1.

The data yields a formally verified non-monotonicity result: α(Paley(97)) = 6 > 5 = α(Paley(101)), so α of Paley graphs is not monotone in p.
```lean
theorem paley_alpha_not_monotone :
    independenceNumber (paley 97) 6 ∧ independenceNumber (paley 101) 5
```

**Langford pairing** (`Langford.lean`) — No Langford pairing of orders 6, 9 and 10 exists. The order-10 proof is satsuma's symmetry breaking (`def_order`, `load_order`, one `dom` step) followed by CaDiCaL's core lemmas as `rup` steps.
```lean
-- Langford namespace
theorem langford6_impossible : ¬hasLangfordPairing 6
theorem langford9_impossible : ¬hasLangfordPairing 9
theorem langford10_impossible : ¬hasLangfordPairing 10
```

**Schur number** (`Schur.lean`) — S(2) = 4: {1,...,4} has a Schur-free 2-coloring but {1,...,5} does not. Generalized to k colors: S(3) = 13 ({1,...,13} has a Schur-free 3-coloring, checked by the Lean kernel, and {1,...,14} has none), with a direct encoding (at-least-one color per element plus no monochromatic triple).
```lean
-- Schur namespace
theorem schur_number_2 : schurNumber 4
theorem schur14_impossible : ¬hasKSchurFreeColoring 3 14
theorem schur_number_3 : hasKSchurFreeColoring 3 13 ∧ ¬hasKSchurFreeColoring 3 14
```

**Van der Waerden number** (`VanDerWaerden.lean`) — W(2,3) = 9: {1,...,8} has an AP-free 2-coloring but {1,...,9} does not. Generalized to k-term APs: W(2,4) = 35 ({1,...,34} has a 2-coloring without a monochromatic 4-term AP, checked by the Lean kernel, and {1,...,35} has none).
```lean
-- VanDerWaerden namespace
theorem vdw_number_2_3 : vanDerWaerdenNumber 9
theorem vdw35_impossible : ¬hasKAPFreeColoring 4 35
theorem vdw_number_2_4 : hasKAPFreeColoring 4 34 ∧ ¬hasKAPFreeColoring 4 35
```

**Ramsey number** (`Ramsey.lean`) — R(3,3) = 6: K₅ has a 2-coloring without a monochromatic triangle but K₆ does not. Generalized to asymmetric R(s,t): R(3,4) ≤ 9 and R(3,5) ≤ 14 verified. The R(3,5) proof breaks the vertex symmetry with satsuma's dominance steps (13 `dom` steps under a lexicographic order) before the CDCL refutation; plain CDCL does not refute the unbroken K₁₄ formula within 20 minutes.
```lean
-- Ramsey namespace
theorem ramsey_3_3 : ramseyNumber 6
theorem ramsey9_34_impossible : ¬hasAsymRamseyFreeColoring 9 3 4
theorem ramsey14_35_impossible : ¬hasAsymRamseyFreeColoring 14 3 5
```

**Equitable coloring** (`EquitableColoring.lean`) — The equitable chromatic number of K_{3,3,1} is 5.
```lean
-- EquitableColoring namespace
theorem k331_eq_chromatic : equitableChromaticNumber k331 5
```

**Pigeonhole principle** (`Tests/Reflect.lean`, `applications/php/`) — PHP(3,2) is unsatisfiable. Exercises the `red` rule for symmetry breaking via a cyclic substitution witness.
```lean
theorem php32_red_reflect : OPBUnsat s  -- s: the text of applications/php/php32.opb
```

**Bin packing** (`BinPacking.lean`) — 12 items of sizes [10,9,8,8,6,5,4,4,4,4,4,4] do not fit into 5 bins of capacity 14. The total size equals 5×14 = 70 (not refutable by weight alone); unsatisfiability follows from a rounding argument on the capacity constraints. The optimization form (`binpack_opt_reflect`, bin-use variables `y_j`, objective `min: Σ y_j`) proves that 6 bins are the minimum from one proof with 6 or with 7 bins available.
```lean
-- BinPacking namespace
theorem bp12_5_impossible : ¬hasPacking inst12_5
theorem bp12_m6_minBins : minBins inst12_m6 6
theorem bp12_m7_minBins : minBins inst12_m7 6
```

**Vertex cover** (`VertexCover.lean`) — Minimum vertex covers from one optimization proof each (`vertex_cover_reflect`): the Petersen graph needs 6 vertices, Paley(13), Paley(17) and Paley(29) need 10, 14 and 25.
```lean
-- VertexCoverShowcase namespace
theorem petersen_tau : vertexCoverNumber petersen 6
theorem paley13_tau  : vertexCoverNumber (paley 13) 10
theorem paley17_tau  : vertexCoverNumber (paley 17) 14
theorem paley29_tau  : vertexCoverNumber (paley 29) 25
```

**Chromatic number** (`Chromatic.lean`) — Colour-class variables with colour-use indicators, objective `min: Σ y_c` (`chromatic_reflect g k c` with `k` colours available): the Petersen graph has chromatic number 3 and the Grötzsch graph (Mycielski of C₅) has chromatic number 4.
```lean
-- ChromaticShowcase namespace
theorem petersen_chi  : chromaticNumber petersen 3
theorem groetzsch_chi : chromaticNumber groetzsch 4
```

**Predicate convention:** `schurNumber n` and `independenceNumber G n` assert that `n` is the largest value for which the feasibility condition holds (it holds for `n` and fails for `n + 1`). `vanDerWaerdenNumber n` and `ramseyNumber n` state the number itself, the least size without a good coloring: `0 < n`, the condition holds for `n - 1` and fails for `n`. For example, `ramseyNumber 6` means K₅ admits a Ramsey-free 2-coloring but K₆ does not, so R(3,3) = 6. `vertexCoverNumber G n`, `chromaticNumber G n`, `equitableChromaticNumber G n` and `minBins inst n` assert that `n` is the least value for which the condition holds.

## Trust base

Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus evaluation axioms (`_native.<command>.ax_<n>`, recorded by `Lean.Meta.nativeEqTrue`, the mechanism behind `native_decide`). Each reflection-command check introduces one evaluation axiom about the fast checker, asserting that the compiled fast checker accepts the proof: `Fast.checkProofBoolFast` (or `Fast.checkProofClaimBoolFast`) for `veripb_reflect_array` and the application commands, and for `veripb_reflect` `Fast.checkOPBBoolFast` (or `Fast.checkOPBClaimBoolFast`), which parse the OPB text with `parseOPBNamed` and then run the fast checker; a final theorem may depend on several evaluation axioms, one for each checker run it uses. The witness checks and the exhaustive search of the applications are evaluated by the Lean kernel (`decide`, `decide +kernel`) and add no axiom beyond the standard ones. The proof term transfers the checker axiom to the verified checker with the kernel-checked equality `StepRefine.checkProofBoolFast_eq` (or `StepRefine.checkProofClaimBoolFast_eq`) and applies its soundness theorem; for `veripb_reflect` the proof term is `Fast.checkOPBBoolFast_sound s c ax` (or `Fast.checkOPBClaimBoolFast_sound s c k ax`), whose kernel-checked proof composes these equalities and soundness theorems with the parser theorem `OPBRefine.parseOPBNamed_toOption` (the parser computes the instance of the specification) and the semantics theorems of `PBCatcher/OPBSemantics.lean` (the normal form keeps the meaning of the text). `scripts/Axioms.lean` (run by CI) scans the modules of the project, including the tests that the build imports, but not the audit scripts themselves and not files outside the package (selected by ``m.getRoot == `PBCatcher || m == `PBCatcherKernel`` in `scripts/AxiomAudit.lean`); it checks that the refinement theorems (these two, `StepRefine.proofClaimFast?_eq`, the corollaries `StepRefine.checkProofBoolFast_sound` and `StepRefine.checkProofClaimBoolFast_sound`, `NormRefine.normalizeConstrFast_eq`, the OPB parser and semantics theorems and the two soundness theorems on the text) and every `@[csimp]` theorem of the project (`NormRefine.normalizeConstr_eq_fast` and the six tail-recursive forms) use only the three standard axioms, and that every native axiom has the type `e = true` where `e` is either an application of one of the four fast entry points, or a `native_decide` term that reaches no checker entry point or step loop through definition bodies; the audit rejects native axioms of this second kind as well (the project has none). The re-evaluation of the native axioms uses the currently loaded checker code; a hand-written axiom of an accepted type whose evaluation is true is not told apart from one that `nativeEqTrue` recorded. `scripts/AxiomsNeg.lean` (also run by CI) checks that forged and wrapped native axioms are rejected. `scripts/NativeConsistency.lean` (also run by CI) checks that the compiled path of the six checker entry points and of the terms that the application commands evaluate natively (the project constants in the evaluated terms of the project's native axioms, and the encoders, variable counts and objectives that the application commands pass) contains no project `opaque` other than the `partial` proof parsers (also when reached through their `_unsafe_rec` names), no project `@[extern]`, no project `@[implemented_by]` or `unsafe` definition other than the generated `T.ctorIdx` pairs, no project constant whose stored type names `IO`, `BaseIO`, `EIO` or `ST`, and no `unsafeBaseIO`, `unsafeIO` or `unsafeEIO`; for one UNSAT certificate it checks that native evaluation refuses the negation of an accepted check (directly, through a second read and through the parser), and for that certificate and one BOUNDS certificate that the `veripb_reflect` theorem states the text of the OPB file and that user shadows of names, instances and notation do not change the statement that `veripb_reflect` generates. The audit also requires every imported module to be a project module (or the audit library `AxiomAudit`) loaded from the project's build directory or a module loaded from the toolchain's `lib/lean` (recognized by the location of the file), and rejects every `@[init]` and `@[builtin_init]` entry of a project module. The audit reads the declarations as they are stored in the `.olean` files, so a theorem added with the kernel check switched off (`set_option debug.skipKernelTC true`, `addDeclWithoutChecking`) can pass it. It collects the axioms of a project constant by walking the stored type and value of each module's own copy (Lean's import accepts one theorem name with the same type from several modules), not from the axiom lists that Lean 4.36 stores in each `.olean` file (for an imported constant `collectAxioms` reads the stored list, which meta code of its module can change); it uses `collectAxioms` for toolchain constants only. `scripts/replay.sh` (run by CI after the audit) rejects stored declarations of the project that the kernel does not accept (other than `unsafe` and `partial` ones, which `leanchecker` skips): it replays the declarations of each project `.olean` file with `leanchecker`, one process per module, and fails if the build directory contains module-system part files (`.olean.server`, `.olean.private`), which `leanchecker` would replay in place of the `.olean`; it leaves out the root `PBCatcher`, which only imports the other modules and which the audit requires to declare no constants. `scripts/replay_neg.sh` (also run by CI) runs the replay on fixture directories and checks that it rejects a theorem added without the kernel and a planted part file and accepts an honest module. The replay takes the toolchain modules as given and runs the same kernel as the build, so it is not an independent verifier; it says nothing about compiler state or the shared library. `scripts/tripwire.sh` (also run by CI) searches the project sources for meta code that can change the environment, compiler state or kernel checking (`run_meta`, `modifyEnv`, `initialize`, `[init`, `skipKernelTC`, `unsafe` and others); it detects a first use and is not a guarantee. Scope of these checks: for the project as CI builds it from the tracked sources, the audit, the replay and their controls detect disallowed axioms of theorems, safe definitions and safe `opaque` constants (including native axioms of another form or whose evaluation is not true when rerun), project axioms that are not native axioms, a strict-list name or `@[csimp]` rule that is not a theorem, a `@[csimp]` entry of a project module for a theorem outside the strict list, a stored declaration that the kernel does not accept, `@[implemented_by]` outside the generated `T.ctorIdx` pairs, `@[extern]`, `@[export]`, a constant named `f._unsafe_rec` (the name under which the compiler looks for the code of `f`) that is not a `partial` definition (by name and kind), `@[init]` and `@[builtin_init]` entries, imported modules from outside the project build and the toolchain, and module-system part files. Strict-list theorems are identified by name and kind, not by statement. The checks do not cover arbitrary code that a project module runs at elaboration time (meta code can change the environment, compiler state or files; the tripwire detects only a first use of the listed constructs), transient attribute changes (Lean accepts a second `attribute [implemented_by g] f`, so code compiled in between can use another target than the final state that the audit reads), the toolchain itself (kernel, compiler and shipped modules), the correspondence of the shared library to the sources beyond what the checks above test, or theorems that users produce in their own files. Trusted: the Lean compiler, the runtime and the core-library primitives (including core `implemented_by`/`extern` code); for the theorems of `veripb_reflect`, the specification `PBCatcher/OPBSpecCore.lean` as the meaning of an OPB text (159 code lines, no imports; a theorem is about the text in its statement, not about a file on disk); for the application commands, the encodings and their statements. The proof parser's `partial` functions are opaque to the logic, and soundness holds for every parser output. No project-level `@[implemented_by]` remains other than constructor-index functions `T.ctorIdx` of the form that Lean generates for inductive types (the audit checks each against the generator's terms), and no `@[extern]`; compiled code runs `normalizeConstr` as `normalizeConstrFast` by the kernel-checked `@[csimp]` rule `NormRefine.normalizeConstr_eq_fast` (and six tail-recursive forms by their rules); what stays trusted is that the compiler applies the rules as specified.

## Building

Requires [elan](https://github.com/leanprover/elan). The `lean-toolchain` file pins the exact Lean version.

```
lake build                 # build everything
lake build PBCatcherKernel    # build kernel, refinement proofs and tests only
```

The checker modules are precompiled to native code (`precompileModules`, like `bv_decide`), so all certificate checks — including the 11 Paley graph independence numbers in `IndependentSet.lean` — run compiled rather than interpreted.

## Benchmarks

`applications/benchmark.py` measures end-to-end verification times (one `veripb_reflect` command per instance, in a fresh `lean` process) for all showcase theorems; `applications/timing.lean` times the checker alone.
```
python3 applications/benchmark.py           # Lean verification times
python3 applications/benchmark.py --full    # Also re-solve + re-elaborate
```
The `--full` mode requires [RoundingSat](https://gitlab.com/MIAOresearch/software/roundingsat) and [VeriPB](https://gitlab.com/MIAOresearch/software/VeriPB) in PATH. Both scripts load the precompiled checker libraries; a plain `lake env lean` run does not, and then the checker executes in Lean's IR interpreter, about 20x slower.

Independence numbers of Paley graphs, v0.4.0 on an Apple M2 (Lean 4.30.0):

| p | proof lines | fast checker | of which parsing | `veripb_reflect` end-to-end |
|---|---|---|---|---|
| 53 | 1,848 | 28 ms | 8 ms | 0.97 s |
| 73 | 9,808 | 176 ms | 45 ms | 1.29 s |
| 89 | 36,795 | 787 ms | 174 ms | 2.06 s |
| 101 | 62,924 | 1.33 s | 0.29 s | 2.83 s |

The end-to-end time includes about 0.7 s of Lean startup and, for Paley(101), 0.6 s for compiling the auxiliary definition that `nativeEqTrue` evaluates (the constraint array as a Lean term). The native VeriPB checker verifies the Paley(101) proof in 0.23 s. Certificates whose additions produce many blocked cancellations of complementary pairs are normalized by a routine that is cubic in the constraint length in the worst case.

The paper reports 200 s for Paley(101) with v0.3.1. That figure was a benchmarking error: the script ran the checker in Lean's IR interpreter instead of the precompiled native code that `lake build` uses. Measured correctly, v0.3.1 took 9.3 s; v0.4.0 brings this to 2.8 s (checker 6.2 s to 1.3 s) through the array-based runtime checker and the byte-level parser. The paper's conclusion that PBLean is about 200x slower than VeriPB should read about 12x end-to-end, or 6x for the checker alone.

## References

- S. Szeider. *PBLean: Pseudo-Boolean Proof Certificates for Lean 4.* [arXiv:2602.08692](https://arxiv.org/abs/2602.08692), 2026.
- [VeriPB proof system](https://gitlab.com/MIAOresearch/software/VeriPB)
- B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström. *Certified Symmetry and Dominance Breaking for Combinatorial Optimisation.* AAAI 2022.
- [RoundingSat PB solver](https://gitlab.com/MIAOresearch/software/roundingsat)

## License

Apache 2.0. See [LICENSE](LICENSE).
