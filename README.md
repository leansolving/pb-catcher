# pb-catcher: VeriPB Proof Certificates for Lean 4

[![CI](https://github.com/leansolving/pb-catcher/actions/workflows/ci.yml/badge.svg)](https://github.com/leansolving/pb-catcher/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)

**pb-catcher** provides verified pseudo-Boolean (PB) proof checking in Lean 4 (a pseudo-Boolean constraint is a linear inequality over 0/1 literals). It reads certificates in the kernel format of [VeriPB](https://gitlab.com/MIAOresearch/software/VeriPB) and produces Lean theorems. VeriPB is a checker of pseudo-Boolean certificates of unsatisfiability, satisfiability and optimality bounds. pb-catcher is analogous to `Std.Tactic.BVDecide` (the library of Lean's `bv_decide` tactic, which checks LRAT certificates), but for pseudo-Boolean reasoning. VeriPB's kernel format is the fully elaborated proof format produced by `veripb --elaborate`, in which every inference step is made explicit; in this README, a file in this format is called a certificate. The checker runs as compiled native code (see [Trust](#trust)). The command `veripb_reflect` states its theorems about the text of the OPB file (the input instance in the OPB text format of pseudo-Boolean solvers). pb-catcher is a standalone Lean 4 project with no Mathlib dependency.

<p align="center"><img src="docs/overview.svg" alt="A pseudo-Boolean solver solves the OPB file, veripb --elaborate turns its log into a certificate, and veripb_reflect runs the fast checker, which is proved equal to the verified checker, and produces a Lean theorem about the OPB text that the Lean kernel checks, with the Lean compiler trusted for the native run." width="880"></p>

The verdict of the fast checker, the function that is compiled and run, is included in the proof as one native axiom (the axiom that `Lean.Meta.nativeEqTrue` records for one native evaluation), so the Lean compiler is trusted, and the Lean kernel checks everything else.

**Paper:** [arXiv:2602.08692](https://arxiv.org/abs/2602.08692). The tool was called PBLean until v0.6.0; it is part of the catcher family with [lrat-catcher](https://github.com/leansolving/lrat-catcher) and [count-catcher](https://github.com/leansolving/count-catcher).

## Building

Building requires [elan](https://github.com/leanprover/elan). The exact Lean version is set in the `lean-toolchain` file.

```
lake build                 # build everything
lake build PBCatcherKernel    # build the checker modules and the tests
```

The checker modules are precompiled to native code (`precompileModules`, like `bv_decide`), so during `lake build` all certificate checks run compiled rather than interpreted.

**Checks and tests**

After `lake build`, the following commands run the CI checks in CI order, then the differential test on the certificates of the [application modules](#application-modules), which takes a few minutes:
```
lake build PBCatcherReflect:shared    # make sure the checker library that the scripts load exists
lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib scripts/Axioms.lean
lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib scripts/AxiomsNeg.lean
lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib scripts/NativeConsistency.lean
sh scripts/replay.sh                  # replays the modules that scripts/Axioms.lean lists
sh scripts/replay_neg.sh
sh scripts/tripwire.sh
lake env lean --load-dynlib=.lake/build/lib/libPBCatcher_PBCatcherReflect.dylib applications/difftest.lean
```
The library file is `.dylib` on macOS and `.so` on Linux, where CI also puts the toolchain's library directory (`lean --print-libdir`) on `LD_LIBRARY_PATH`.

The differential tests are regression tests for the fast checker, which works on arrays, and the verified checker, which is written over lists so that proofs about it are easier (both described under [Architecture](docs/reference.md#architecture)):

- `Tests/Normalize.lean` and `Tests/FastConstr.lean` compare the operations of the fast checker against verbatim copies of the verified definitions on random inputs.
- `Tests/Differential.lean` runs both checkers side by side and requires identical constraint databases after every certificate step.
- `applications/difftest.lean` does the same for the large certificates, with the whole database compared at the start, every 2,000 steps and at the end. In between, it compares the database size, the id counter, the objective fields, the core (VeriPB's core set, a marked subset of the constraint database), the orders (preorders on assignments that a certificate defines) and the newest constraint.
- `Tests/OPBParse.lean` (and `applications/difftest_opb.lean` for large OPB files) compares the byte-level OPB parser with the string-based parser `parseOPBNamedRef` on every OPB file of the repository, on edge cases and on random OPB texts and mutations.

When it is run as in the differential tests, the verified checker uses the proved `@[csimp]` replacement of its normalizer (a proved equation `f = g` by which compiled code runs `g` for `f`). See "Compiled replacements" in [Architecture](docs/reference.md#architecture) for this replacement.

## Usage

`veripb_reflect name "f.opb" "p.pbp"` registers a theorem about the text of the OPB file (a string literal `s` in the statement) that matches the certificate's conclusion. For example, the following file contains a proof that the pigeonhole instance PHP(2,1) of the tests (`PBCatcher/Tests/Reflect.lean`) is unsatisfiable:

```lean
import PBCatcher

veripb_reflect php21_reflect
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/php21_kernel.pbp"
```

**Statement forms**

- The statement is `OPBUnsat s` for `conclusion UNSAT` and `OPBSatisfiable s` for `conclusion SAT`.
- For `conclusion BOUNDS lb : id ub`, the statement gives bounds on the objective. For `min: f` it is `OPBMinBounds s lb ub` (every solution has `f ≥ lb`, some solution has `f ≤ ub`). For `max: f` it is `OPBMaxBounds s (−ub) (−lb)` (every solution has `f ≤ −lb`, some solution has `f ≥ −ub`; VeriPB's bounds are on `−f`). `none` stands for `INF`.
- For `conclusion NONE` the checker checks every step, but there is no claim (what a certificate's conclusion certifies). So the command registers no theorem and reports the error "VeriPB reflection checker rejected the proof".
- `veripb_reflect_array` states the theorem about the parsed constraint array: `formulaUnsat F`, `formulaSatisfiable F` or `formulaBounds F obj offset lb ub` with the normalized objective in minimization form `objVal obj v + offset` (for `max: f` about `−f`).
- For `veripb_reflect_array` statements, the optimum follows from equal bounds by `formulaBounds_optimum`.

**Input and limits**

- `veripb_reflect` refuses a BOUNDS conclusion about a file without an objective (`veripb_reflect_array` accepts it).
- As in VeriPB and CakePB, the certificate must end with the only `output` line, then the only `conclusion` line, then the end line. CakePB is the formally verified proof checker for VeriPB certificates and is built with CakeML ([repository](https://gitlab.com/MIAOresearch/software/cakepb)).
- The OPB dialect is that of VeriPB 3 with restrictions, which include the following. An `x`-name must be canonical (`x0`, `x01` are rejected, since a competition-format reader would read `x01` as `x1`). There is at most one objective, and it must be the first OPB statement. An OPB statement must have nothing but blanks after its `;` (VeriPB ignores such trailing content).
- The differences from the general and the competition OPB formats are listed in `PBCatcher/OPBSpecCore.lean`.
- The text is part of the statement and of the `.olean`, so files above 16,000,000 bytes are refused. Pass a larger limit with the optional trailing argument `(maxOPBBytes := n)`, as in `veripb_reflect name "f.opb" "p.pbp" (maxOPBBytes := 20000000)`, or use `veripb_reflect_array`.

**Subject of the theorems**

- The theorems of `veripb_reflect` are about the OPB text (see the statement forms above).
- The application commands (such as `independent_set_reflect`, see [Application modules](#application-modules)) state theorems about Lean encoding terms.

## Application modules

Each module contains a trusted PB encoding and soundness theorems for a combinatorial problem. The `applications/` directory contains the corresponding OPB encodings and certificates, loaded at elaboration time. Files are named as in `Paley_97.opb` (encoding) and `Paley_97_kernel.pbp` (certificate).

**Independent set** (`IndependentSet.lean`). The independence number of Paley graphs is proved for all primes p ≡ 1 (mod 4) from 13 to 101. (Paley(5) is the 5-cycle, with α = 2; it is omitted as trivial.)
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

The same eleven independence numbers are also proved from one *optimization* certificate each (`independent_set_opt_reflect`, namespace `PaleyOptShowcase`). RoundingSat ([repository](https://gitlab.com/MIAOresearch/software/roundingsat)) is a pseudo-Boolean solver that writes VeriPB proofs. It minimizes `-1 x1 ... -1 xp` over the edge constraints, and VeriPB elaborates its proof into a certificate that ends with `conclusion BOUNDS -k : id -k : solution`. By the theorem `independenceNumber_of_bounds`, this conclusion implies `independenceNumber (paley p) k`. Here pb-catcher proves both directions from a single certificate. In the decision form above, pb-catcher needs an UNSAT certificate plus a witness for each theorem, and the Lean kernel checks the witness.

The theorem below states the formally verified values α(Paley(97)) = 6 and α(Paley(101)) = 5. Since 6 > 5, α of Paley graphs is not monotone in p.
```lean
theorem paley_alpha_not_monotone :
    independenceNumber (paley 97) 6 ∧ independenceNumber (paley 101) 5
```

**Langford pairing** (`Langford.lean`). No Langford pairing of orders 6, 9 and 10 exists. The order-10 certificate starts with the symmetry breaking (`def_order`, `load_order`, one `dom` step) of satsuma, a symmetry-breaking tool for CNF formulas. It continues with the lemmas of CaDiCaL's refutation as `rup` steps.
```lean
-- Langford namespace
theorem langford6_impossible : ¬hasLangfordPairing 6
theorem langford9_impossible : ¬hasLangfordPairing 9
theorem langford10_impossible : ¬hasLangfordPairing 10
```

**Schur number** (`Schur.lean`). S(2) = 4: {1,...,4} has a Schur-free 2-coloring but {1,...,5} does not. The module also covers k colors with a direct encoding (at-least-one color per element plus no monochromatic triple). It contains a proof of S(3) = 13. The set {1,...,13} has a Schur-free 3-coloring, which the Lean kernel checks, and {1,...,14} has none.
```lean
-- Schur namespace
theorem schur_number_2 : schurNumber 4
theorem schur14_impossible : ¬hasKSchurFreeColoring 3 14
theorem schur_number_3 : hasKSchurFreeColoring 3 13 ∧ ¬hasKSchurFreeColoring 3 14
```

**Van der Waerden number** (`VanDerWaerden.lean`). W(2,3) = 9: {1,...,8} has a 2-coloring without a monochromatic 3-term arithmetic progression (AP) but {1,...,9} does not. The module also covers k-term APs and contains a proof of W(2,4) = 35. The set {1,...,34} has a 2-coloring without a monochromatic 4-term AP, which the Lean kernel checks, and {1,...,35} has none.
```lean
-- VanDerWaerden namespace
theorem vdw_number_2_3 : vanDerWaerdenNumber 9
theorem vdw35_impossible : ¬hasKAPFreeColoring 4 35
theorem vdw_number_2_4 : hasKAPFreeColoring 4 34 ∧ ¬hasKAPFreeColoring 4 35
```

**Ramsey number** (`Ramsey.lean`). R(3,3) = 6: K₅ has a 2-coloring without a monochromatic triangle but K₆ does not. The module also covers asymmetric R(s,t) and contains proofs of R(3,4) ≤ 9 and R(3,5) ≤ 14. In the R(3,5) certificate, the vertex symmetry is broken by satsuma's dominance steps (13 `dom` steps under a lexicographic order; the dominance rule may drop solutions that have a smaller solution in the order, Bogaerts et al., see [References](#references)) before the CDCL refutation.
```lean
-- Ramsey namespace
theorem ramsey_3_3 : ramseyNumber 6
theorem ramsey9_34_impossible : ¬hasAsymRamseyFreeColoring 9 3 4
theorem ramsey14_35_impossible : ¬hasAsymRamseyFreeColoring 14 3 5
```

**Equitable coloring** (`EquitableColoring.lean`). The equitable chromatic number of K_{3,3,1} is 5.
```lean
-- EqColoringShowcase namespace
theorem k331_eq_chromatic : equitableChromaticNumber k331 5
```

**Bin packing** (`BinPacking.lean`). 12 items of sizes [10,9,8,8,6,5,4,4,4,4,4,4] do not fit into 5 bins of capacity 14. The total size equals 5×14 = 70, so a comparison of total size and total capacity does not refute a packing. Unsatisfiability follows from a rounding argument on the capacity constraints. The optimization form (`binpack_opt_reflect`) has bin-use variables `y_j` and the objective `min: Σ y_j`. In this form, pb-catcher proves the minimum of 6 bins twice, each time from one certificate: once with 6 and once with 7 bins available.
```lean
-- BinPacking namespace
theorem bp12_5_impossible : ¬hasPacking inst12_5
theorem bp12_m6_minBins : minBins inst12_m6 6
theorem bp12_m7_minBins : minBins inst12_m7 6
```

**Vertex cover** (`VertexCover.lean`). Minimum vertex covers are proved from one optimization certificate each (`vertex_cover_reflect`). The Petersen graph needs 6 vertices, and Paley(13), Paley(17) and Paley(29) need 10, 14 and 25.
```lean
-- VertexCoverShowcase namespace
theorem petersen_tau : vertexCoverNumber petersen 6
theorem paley13_tau  : vertexCoverNumber (paley 13) 10
theorem paley17_tau  : vertexCoverNumber (paley 17) 14
theorem paley29_tau  : vertexCoverNumber (paley 29) 25
```

**Chromatic number** (`Chromatic.lean`). The encoding has color-class variables with color-use indicators and the objective `min: Σ y_c` (`chromatic_reflect g k c` with `k` colors available). The Petersen graph has chromatic number 3 and the Grötzsch graph (Mycielski of C₅) has chromatic number 4.
```lean
-- ChromaticShowcase namespace
theorem petersen_chi  : chromaticNumber petersen 3
theorem groetzsch_chi : chromaticNumber groetzsch 4
```

**Pigeonhole principle** (`Tests/Reflect.lean`, `applications/php/`, a test without an encoding module). PHP(3,2) is unsatisfiable. The test exercises the `red` rule for symmetry breaking via a cyclic substitution witness.
```lean
theorem php32_red_reflect : OPBUnsat s  -- s: the text of applications/php/php32.opb
```

**Predicate convention:** `schurNumber n` and `independenceNumber G n` assert that `n` is the largest value for which the feasibility condition holds (it holds for `n` and fails for `n + 1`). `vanDerWaerdenNumber n` and `ramseyNumber n` state the number itself, which is the least size without a coloring of the required kind. They assert that `0 < n` and that the condition holds for `n - 1` and fails for `n`. `vertexCoverNumber G n`, `chromaticNumber G n`, `equitableChromaticNumber G n` and `minBins inst n` assert that `n` is the least value for which the condition holds.

**Writing your own**

The theorems of each module are registered by commands such as this one from `PBCatcher/IndependentSet.lean`, which proves that Paley(13) has no independent set of size 4:
```lean
independent_set_reflect paley13_no_is4 (paley 13) 4
  "applications/paley/Paley_13_kernel.pbp"
```
The code blocks above contain the statements of the produced theorems. These theorems are built from such commands and from witnesses checked by the Lean kernel.

Downstream projects that produce `formulaUnsat` theorems from their own encodings can call `PBCatcher.Reflect.mkFormulaUnsatProof` to build the proof term by reflection instead of assembling it by hand. The function is in `PBCatcher.ReflectCmd` (import that module or `PBCatcher`).

## Trust

Below is a summary of the trust base and the verdicts of pb-catcher.

- A produced theorem depends on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus one native axiom for each checker run in its proof.
- The fast checker that runs is proved equal to the verified checker, and the proof term of each produced theorem contains this equality, which the Lean kernel checks.
- The Lean compiler, the runtime and the core-library primitives are trusted, and so are the specification `PBCatcher/OPBSpecCore.lean` as the meaning of an OPB text (for `veripb_reflect`) and the Lean encodings (for the application commands). The certificate parser needs no trust, since the soundness theorem applies to every parser output.
- CI runs the axiom audit with its negative controls, the check of the compiled-code dependencies, the Lean kernel replay and the tripwire (a search of the project sources for meta code). These checks apply to the project as CI builds it, not to theorems that users produce in their own files.
- pb-catcher's verdict differs from that of VeriPB and CakePB on some certificates. It follows CakePB on the formula line and on `rup` (reverse unit propagation), and `veripb_reflect` and the application commands reject every `deld` (deletion) inside a subproof, as VeriPB does.

The reference file contains the [architecture](docs/reference.md#architecture), the [supported VeriPB rules](docs/reference.md#supported-veripb-rules), the [full list of differences](docs/reference.md#known-differences-from-veripb-3-and-cakepb) and the [trust base](docs/reference.md#trust-base).

## Benchmarks

`applications/benchmark.py` measures end-to-end verification times (one `veripb_reflect` command per instance, in a fresh `lean` process) for five combinatorial certificates (Langford L(2,6), Schur S(2), van der Waerden W(2,3), Ramsey R(3,3), the equitable coloring of K_{3,3,1}) and the eleven Paley decision certificates. With `--mis` it measures these times for the Paley optimization certificates instead. `applications/timing.lean` times the checker alone.
```
python3 applications/benchmark.py           # Lean verification times
python3 applications/benchmark.py --full    # Also re-solve + re-elaborate
```
The `--full` mode requires [RoundingSat](https://gitlab.com/MIAOresearch/software/roundingsat) and [VeriPB](https://gitlab.com/MIAOresearch/software/VeriPB) in PATH. `applications/benchmark.py` passes the precompiled checker library to `lean` (`--load-dynlib`); `applications/timing.lean` must be run with that flag (the command is in its header). A plain `lake env lean` run does not load it, and then the checker executes in Lean's IR interpreter, which is about 17 times slower on the Paley(101) certificate.

**Performance limit**

- Certificates whose additions produce many blocked cancellations of complementary pairs are normalized by a routine that is cubic in the constraint length in the worst case.

## References

- S. Szeider. *PBLean: Pseudo-Boolean Proof Certificates for Lean 4.* [arXiv:2602.08692](https://arxiv.org/abs/2602.08692), 2026. Erratum: the paper reports 200 s for Paley(101) with v0.3.1, a benchmarking error (the script ran the checker in Lean's IR interpreter instead of the precompiled native code), and measured correctly v0.3.1 took 9.3 s.
- [VeriPB proof system](https://gitlab.com/MIAOresearch/software/VeriPB)
- B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström. *Certified Symmetry and Dominance Breaking for Combinatorial Optimisation.* AAAI 2022.
- [RoundingSat PB solver](https://gitlab.com/MIAOresearch/software/roundingsat)

## License

Apache 2.0. See [LICENSE](LICENSE).
