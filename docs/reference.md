# pb-catcher reference

This file contains the architecture of pb-catcher, the supported VeriPB rules, the known differences from VeriPB 3 and CakePB, and the trust base. Its commands and terms are introduced in the [README](../README.md).

## Architecture

| Layer | File | Description |
|-------|------|-------------|
| Core | `PBCatcher/PseudoBoolean.lean` | PB constraint types, evaluation, soundness lemmas |
| Core | `PBCatcher/Dominance.lean` | Order semantics (orders are preorders on assignments that a certificate defines) and soundness theorems of the dominance rule, which may drop solutions that have a smaller solution in the order (Bogaerts et al., see [References](../README.md#references)) |
| Metaprogram | `PBCatcher/FromVeriPB.lean` | Parser, normalization, and the command `veripb_proof`: `Expr`-level construction of a proof term that the Lean kernel checks, for a DIMACS CNF formula and a subset of the rules, without native evaluation |
| Reflection | `PBCatcher/ReflectCheck.lean` | Verified checker definitions (pol, RUP, redundance, dominance and order goals) |
| Reflection | `PBCatcher/ReflectFast.lean` | Fast checker (`Fast.checkProofBoolFast`, `Fast.checkProofClaimBoolFast`), the code that native evaluation runs |
| Reflection | `PBCatcher/Reflect.lean` | Verified checker `checkProofBool`, `proofClaim?` (step loop), soundness proofs, `Expr` builders |
| Refinement | `PBCatcher/{ReflectFastRefine,NormalizeRefine,NormalizeFRefine,FConstrRefine,IndexRefine,StepRefine}.lean` | Proofs that the fast checker equals the verified checker (`StepRefine.checkProofBoolFast_eq`, `StepRefine.proofClaimFast?_eq`, `StepRefine.checkProofClaimBoolFast_eq`, `NormRefine.normalizeConstrFast_eq`) |
| Specification | `PBCatcher/OPBSpecCore.lean` | Trusted meaning of an OPB text: lexical layer, statements, `OPBUnsat`, `OPBSatisfiable`, `OPBMinBounds`, `OPBMaxBounds` |
| OPB proofs | `PBCatcher/{OPBSpec,OPBSemantics,OPBRefine}.lean` | Variable table and normal form; the normal form has the same meaning; the byte-level OPB parser computes the specification (`OPBRefine.parseOPBNamed_toOption`) |
| Commands | `PBCatcher/ReflectText.lean`, `PBCatcher/ReflectCmd.lean` | `veripb_reflect` (theorems about the OPB text), `veripb_reflect_array`, `mkFormulaUnsatProof`, `mkClaimProof`: native evaluation of the fast checker, with its proved equality to the verified one in the proof term |

`lake build PBCatcherKernel` builds the modules of this table and the tests (its root file `PBCatcherKernel.lean` imports them); `lake build` adds the application modules.

pb-catcher checks certificates by reflection. A Boolean checker with a proved soundness theorem runs as compiled native code via `Lean.Meta.nativeEqTrue` (the mechanism behind `native_decide`). As with `bv_decide`, the Lean compiler is part of the trust base.

**Two checkers, proved equal**

- The verified checker (`checkProofBool`, `proofClaim?`) is written over lists so that proofs about it are easier. The fast checker works on arrays and is the function that is compiled and run.
- The reflection commands are `veripb_reflect`, `veripb_reflect_array` and the application commands (as opposed to `veripb_proof`). Each of their checker runs introduces one native axiom, the axiom that `Lean.Meta.nativeEqTrue` records for one native evaluation. The axiom names the fast checker itself, not the verified checker. For `veripb_reflect_array` and the application commands the axiom states that `Fast.checkProofBoolFast` (or `Fast.checkProofClaimBoolFast`) accepts. For `veripb_reflect` it states that `Fast.checkOPBBoolFast` (or `Fast.checkOPBClaimBoolFast`) accepts; these parse the OPB text and then run the fast checker.
- The equality `StepRefine.checkProofBoolFast_eq` (or `StepRefine.checkProofClaimBoolFast_eq`) is a theorem that the Lean kernel checks. In the proof term, the native axiom is rewritten with this equality to the statement that the verified checker accepts, and the soundness theorem of the verified checker is applied. For `veripb_reflect` this happens inside the proof of `Fast.checkOPBBoolFast_sound` (or `Fast.checkOPBClaimBoolFast_sound`), which is applied in the proof term.
- A produced theorem may depend on several native axioms, one for each checker run in its proof.

**Compiled replacements**

- The fast checker calls the verified normalizer `normalizeConstr`, which compiled code runs as the array normalizer `normalizeConstrFast` through the `@[csimp]` rule `NormRefine.normalizeConstr_eq_fast`.
- The project has seven `@[csimp]` rules. They are this one and six tail-recursive runtime forms of recursive definitions (`Reflect.mkDBRec_eq_tr`, `Sat.PB.evalSum_eq_tr`, `Sat.PB.coeffSumR_eq_tr`, `Sat.PB.substConstSum_eq_tr`, `Sat.PB.substRemainingTerms_eq_tr`, `Reflect.impCostSum_eq_tr`). All seven are in the audit's strict list (spelled out under [Trust base](#trust-base)).
- The project has no `@[implemented_by]` other than constructor-index functions `T.ctorIdx` of the form that Lean generates for inductive types, and no `@[extern]` (see the axiom audit under [Trust base](#trust-base)).

**Witness checks**

- The Lean kernel evaluates the witness checks of the applications and the exhaustive search showing that K_{3,3,1} has no equitable coloring with at most 3 colors, with `decide` and `decide +kernel`. The witnesses are the Paley independent-set witnesses, the Schur, Ramsey and van der Waerden witnesses, and the equitable 5-coloring of K_{3,3,1}. The witness checks and the search depend only on standard axioms. So the only native evaluation is the checker run, and for the application commands also the encoder that computes its input.

The trusted components and the guarantees of the CI checks are listed under [Trust base](#trust-base).

## Supported VeriPB rules

- `pol` (polynomial arithmetic: `+`, `*`, `d`, `s`, `w` weakening, `-`, `c` division in variable form, `n`/`m` mixed-integer rounding)
- `rup` (reverse unit propagation)
- `ia` (implication)
- `pbc`/`subproof`/`qed` (proof by contradiction)
- `red` (redundance-based strengthening with explicit subproofs and proof goals: the obligations of the step, each proved in a nested subproof); in `red` and `dom` the keyword `begin` is accepted in place of `subproof`
- `deld`/`delc` (deletion, including checked core deletion `delc id : witness : subproof`; the core is VeriPB's core set, a marked subset of the constraint database)
- `core id` and `core range lo hi` (`core range` adds the constraints with ids from lo to hi - 1 to the core; CakePB does not parse it), `strengthening_to_core`
- `sol`/`soli`/`obji` (solution logging and objective-improvement assertions)
- `eobj`/`obju new|diff` (objective equality and objective updates with core-only subproofs)
- `f` (formula size)
- `output NONE` and `output DERIVABLE/EQUISATISFIABLE/EQUIOPTIMAL FILE`
- `conclusion UNSAT/SAT/BOUNDS`. The checker rejects `conclusion UNSAT` after a logged solution, as VeriPB and CakePB do. It also checks the steps of a certificate with `conclusion NONE`, but no theorem follows from such a certificate (see [Usage](../README.md#usage)).
- `def_order` (spec, transitivity and reflexivity proofs checked, with the conditions listed under the [known differences](#known-differences-from-veripb-3-and-cakepb))
- `load_order`
- `dom` (dominance-based strengthening under a loaded order, with `scope leq`/`scope geq` blocks and the conditions listed under the [known differences](#known-differences-from-veripb-3-and-cakepb))
- `red`, checked `delc` and `obju` while an order is loaded (`red` and checked `delc` with the conditions listed under the known differences)

`output ... IMPLICIT/PERMUTATION/CONSTRAINTS` is parsed but rejected by the checker.

## Known differences from VeriPB 3 and CakePB

pb-catcher has the following known differences from VeriPB 3 and CakePB in checking certificates. The OPB dialect is described under "Input and limits" in [Usage](../README.md#usage), and the rules that pb-catcher supports under [Supported VeriPB rules](#supported-veripb-rules). VeriPB and CakePB are called the reference checkers below. The verdicts are those of VeriPB 3.0.2, unless an item names another version, and of CakePB at commit `438b8f8`.

**pb-catcher follows CakePB where VeriPB accepts**

- The formula line `f N ;` must directly follow the header and occur nowhere else, as in CakePB (VeriPB 3.0.2 treats the line as optional and compares N with the current number of constraints, which directly after the header is the number of input constraints).
- `rup C : hints` is checked by verified PB unit propagation in one pass over the hints in order, with the negated target only through an explicit `~`, as CakePB checks it (VeriPB repeats passes over the hints until nothing propagates and propagates the negated target first in every check, so it accepts some hint orders that pb-catcher rejects). `veripb_proof` builds an addition-based proof for `rup` steps instead.
- Directly before the end line, a `%` comment line that ends with a carriage return without a line feed is rejected (VeriPB 3.0.2 accepts it; CakePB rejects it). Only a line feed ends a comment, so this comment includes the end line.
- As in CakePB, pb-catcher rejects a `dom` step without a loaded order (VeriPB accepts `dom` without an order). If its subproof closes with `qed : id` on a contradiction, every goal counts as discharged. Otherwise each of its core, order and objective goals must be proved or syntactically discharged, and its strict goal must be proved by an explicit `proofgoal` outside any scope or in `scope geq` (VeriPB autoproves missing goals).
- Under a loaded order, pb-catcher requires a proof or a syntactic discharge of the order goals and the objective goal of `red` and checked `delc` (VeriPB autoproves them). It does not require the order goals when the substitution witness maps no variable of the loaded literals.
- Under a loaded order or under `strengthening_to_core`, pb-catcher requires every constraint to be in the core at a plain `delc` (CakePB; VeriPB accepts). Under `strengthening_to_core` this rejects a plain `delc` while the database contains a constraint derived after `on` (VeriPB 3.0.2 accepts it).
- Under `strengthening_to_core`, pb-catcher adds every constraint to the core at `on` and requires a proof or a syntactic discharge of the `red` goals of core constraints (CakePB; VeriPB only sets a flag and autoproves missing goals).
- Without a loaded order, each goal of a `red` step that is not syntactically discharged needs a `proofgoal` that ends with `qed : id`, unless the subproof itself ends with `qed : id` on a contradiction. pb-catcher rejects a missing database or objective goal and a `proofgoal` that ends with `qed ;` (CakePB rejects both; VeriPB 3.0.2 autoproves the missing goals and accepts the `proofgoal`).
- `ia` without the hint `: id` is parsed and rejected (CakePB rejects it at parse time; VeriPB 3.0.2 accepts it).
- `scope geq` in a `red` is rejected, as by CakePB (VeriPB 3.0.2 accepts an empty `scope geq` there).
- The order's aux variables must not occur in the database, the constraint, the objective or the image of the substitution witness at any `dom`, and at a `red` or checked `delc` that uses a scope or touches the loaded literals and does not close with `qed : id` (CakePB; VeriPB checks none of these conditions and accepts such certificates).
- A `def_order` without a reflexivity block is rejected (CakePB; VeriPB accepts it when every reflexivity goal is trivial).
- `load_order ;` with no order loaded is rejected (CakePB; VeriPB accepts).
- A `spec` block with a step other than `red` is rejected (CakePB; VeriPB accepts).
- Transitivity fresh variables that overlap the order's variables are rejected (CakePB; VeriPB accepts).
- An `obju` without `: subproof`, with a closing `qed : id`, or with an unproved non-trivial goal is rejected (VeriPB autoproves such goals; CakePB rejects them).
- pb-catcher reads the literals of a `sol` step as a complete assignment with every unlisted variable false, as CakePB does. VeriPB first extends them by unit propagation. For example, pb-catcher rejects `sol ~x1 ;` for an OPB file whose only constraint is `x2 >= 1` (VeriPB 3.0.1 and 3.0.2 accept it). The assignment that VeriPB writes during elaboration is accepted.
- For the lower bound of `conclusion BOUNDS`, pb-catcher requires the hint `lb : id`, and the constraint of this hint must imply the bound even when the database contains a contradiction elsewhere (as in CakePB; VeriPB searches the database). A lower bound without the hint is parsed, and the conclusion is then rejected (CakePB rejects it at parse time).

**pb-catcher follows VeriPB where CakePB accepts**

- In the reflection commands N must equal the number of input constraints, as VeriPB checks it (the `veripb_proof` command ignores N; CakePB does not check N).
- A proof of an order goal or an objective goal whose id has a leading zero (`#01`) does not count (CakePB accepts it; VeriPB 3.0.2 rejects it as a syntax error).
- In the reflection commands, pb-catcher rejects every `deld` inside a subproof, proof goal or scope, as VeriPB 3.0.2 does (the `veripb_proof` command executes a `deld` inside a `pbc` on the subproof's copy of the database). CakePB accepts the deletion of an id at or above the subproof's first id, and pb-catcher rejects it. In the proofs of `def_order`, CakePB also accepts the deletion of an id below the proof goal's first id, including the premises.

**Both reference checkers accept, pb-catcher rejects**

- All `rup` hint ids are resolved before propagation, so a step with an unknown id after the conflicting hint is rejected.
- A substitution witness that maps a variable twice to different targets is rejected (both reference checkers use the last entry).
- An OPB objective without terms counts as absent, so `obji`/`eobj`/`obju` on it are rejected (both reference checkers accept).
- An objective without terms, including one that `obju` reduced to a constant, has no objective goal in `red` and `dom`. pb-catcher then rejects a `proofgoal` for `#k+2`, or for `#2` without an order (VeriPB 3.0.2 and CakePB accept it; CakePB has the goal, and it is trivially true).
- `scope leq` in a `red` without a loaded order is rejected (VeriPB 3.0.2 accepts it, and CakePB accepts it with no premises).
- A certificate that names a variable `x<N>` with N greater than a bound is rejected (VeriPB and CakePB accept it). The bound is the OPB parser's variable count plus the number of tokens of the certificate. The variable count is the largest N of an `x<N>` name in the OPB file plus the number of its other variable names; the `#variable=` header is not used. The tokens are the parser's tokens: words separated by blanks and line breaks, each `;` a token of its own; text from `%` to the end of the line is not counted.

**pb-catcher accepts, a reference checker rejects**

pb-catcher accepts these certificates, and the produced theorems are still true:

- A negative degree is clamped to 0 after the coefficients are made non-negative. The constraint stays trivially true, but a sum with it can have a larger degree than in VeriPB and CakePB, which keep the negative degree (`ia 1 x1 >= -1 : 1 ;` added to `x2 >= 1` gives `x1 + x2 >= 1`, not `x1 + x2 >= 0`). pb-catcher therefore accepts steps that need the larger degree.
- A `sol` that lists a variable with both signs (`sol x1 x2 ~x1 ;`) is accepted, as CakePB does (VeriPB 3.0.2 rejects the solution as conflicting in itself).
- A `pol` step with a multiplication by 0 (`0 *`) is accepted, as by CakePB (VeriPB 3.0.2 reports a syntax error).
- Checked deletion under `strengthening_to_core` does not require an empty substitution witness (VeriPB rejects it; CakePB accepts it).
- A database goal of `red` or a core goal of `dom` may be discharged by equality with any proved goal of compatible scope, also one whose own goal CakePB skips as trivial (CakePB rejects it; VeriPB accepts it).
- In the strict goal of `dom` and in the numbered database and core goals, an id with a leading zero is matched by its number (`#02`, `07`) (CakePB accepts them; VeriPB 3.0.2 rejects them as a syntax error).
- Blanks, tabs and line breaks after the end line are accepted (CakePB rejects an empty or blank line there). Any other text, a `%` comment included, is a parse error, as in VeriPB 3.0.2.
- The output line is `output NONE ;` or an output claim `output DERIVABLE|EQUISATISFIABLE|EQUIOPTIMAL FILE ;`. Output claims `output G FILE` are accepted without the output formula when CakePB's bound-side conditions hold (CakePB rejects `EQUISATISFIABLE`/`EQUIOPTIMAL` without the file). The claim about the output formula is not certified. The command says so in its message when the `output` statement starts its line. The produced theorem states only the claim of the `conclusion` line.
- `sol : v` on an instance without an objective is accepted with `v = 0` (CakePB; VeriPB rejects).
- An upper bound above the best solution value and `conclusion SAT`/`UNSAT` on an instance with an objective are accepted (as in CakePB; VeriPB rejects them).
- `conclusion SAT : ;` is read as the all-false assignment, as CakePB does, and accepted when that assignment satisfies the formula. VeriPB 3.0.2 reads it as no hint and rejects it when no solution was logged (it reads an upper bound `ub : ;` likewise).
- A fresh auxiliary variable of a transitivity proof (`fresh_aux_1`) may have a name without the `$` prefix, such as `x1`, as in CakePB (VeriPB 3.0.2 requires the prefix and reports a syntax error). The fresh variables must still be pairwise distinct and distinct from the variables of the order.
- If the subproof of a `dom` step closes with `qed : id` on a contradiction, every goal counts as discharged, also when a `proofgoal` stands in a scope that does not fit its goal (CakePB accepts it; VeriPB 3.0.2 rejects the misplaced `proofgoal`).
- `deld` of an id that no statement has created yet deletes nothing and is accepted, as in CakePB (VeriPB 3.0.2 rejects the id as out of range).

**Other behavior**

- A `red` step without `: subproof` takes two constraint ids in pb-catcher (the negated constraint, then the constraint) and one in VeriPB, so the ids of later constraints differ by one (CakePB does not parse a `red` without `: subproof`).
- The UNSAT entry points `checkProofBool`, `Fast.checkProofBoolFast` and `Fast.checkOPBBoolFast` (entry points are the Boolean top-level functions of the checkers) read the objective with constant 0.
- The reflection commands use them only when the normalized objective has constant 0 or there is no objective, and `veripb_reflect` and `veripb_reflect_array` only when, in addition, the line of the `conclusion` statement starts with `conclusion UNSAT`. Otherwise they check `conclusion UNSAT` with the claim entry point and the file's constant: `min: 1 x1 7 ;` has constant 7, and `min: -1 x1 ;` has the normal form `1 ~x1 - 1` with constant -1. So they reject an `eobj` that omits the constant, such as `eobj 1 x1 ;` for `min: 1 x1 7 ;`, as both reference checkers do.
- Called directly (by hand or through `mkFormulaUnsatProof`), these entry points still accept such an `eobj`. No false theorem follows, since unsatisfiability does not depend on the objective.
- `veripb_reflect` and `veripb_reflect_array` read the claim from the `conclusion` statement in the last 4 MiB of the certificate and evaluate the checker once. The scan only selects the claim: a wrong claim makes the native check fail. If the scan finds no claim, a bound token is longer than 40 bytes, or the checker rejects the claim, the commands run the code of version 0.8.0. The scan runs in the interpreter and reads O(m log m) bytes, where m is at most 4 MiB. On a laptop it took at most 2.2 s (one 4 MiB line of two-byte tokens) and 0.02 s on 4 MiB of comment or blank lines.
- On accepted certificates the statements of these two commands equal those of version 0.8.0. The proof term uses the claim entry point with `.unsat` when a body line starts with `conclusion` followed by `UNSAT` and the real `conclusion` token does not start its line. The output-claim note comes from the real `output` statement.

## Trust base

CI runs six scripts that check the axioms of the project's theorems, the code that native evaluation reaches, the stored declarations and the sources.

**Axioms of a produced theorem**

- A produced theorem depends on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus native axioms (`_native.<command>.ax_<n>`).

**Axiom audit**

- `scripts/Axioms.lean` (run by CI) scans the modules of the project, including the tests that the build imports, but not the audit scripts themselves and not files outside the package.
- It checks that the theorems of its strict list use only the three standard axioms. The strict list contains the refinement theorems (`StepRefine.checkProofBoolFast_eq`, `StepRefine.checkProofClaimBoolFast_eq`, `StepRefine.proofClaimFast?_eq`, the corollaries `StepRefine.checkProofBoolFast_sound` and `StepRefine.checkProofClaimBoolFast_sound`, `NormRefine.normalizeConstrFast_eq`, the OPB parser and semantics theorems and the two soundness theorems on the text) and every `@[csimp]` theorem of the project (`NormRefine.normalizeConstr_eq_fast` and the six tail-recursive forms).
- It accepts a native axiom only if its type is `e = true`, where `e` applies one of the four fast checker entry points `Fast.checkProofBoolFast`, `Fast.checkProofClaimBoolFast`, `Fast.checkOPBBoolFast` or `Fast.checkOPBClaimBoolFast` to its full list of arguments, so it rejects every `native_decide` axiom (the project has none).
- It reruns the evaluation that each native axiom asserts and rejects the axiom if the result is not `true`. For the re-evaluation of the native axioms, the audit uses the currently loaded checker code, and it cannot distinguish a hand-written axiom of an accepted type whose evaluation is true from one that `nativeEqTrue` recorded.
- Lean accepts a `@[csimp]` rule for any constant of type `@f = @g`. The audit's shape check rejects unlisted or non-theorem replacement candidates among the constants of the project modules. The theorems of the strict list are identified by name and kind, not by statement.
- It also rejects disallowed axioms of theorems, safe definitions and safe `opaque` constants, project axioms that are not native axioms, a name in the strict list that is not a theorem, a `@[csimp]` entry of a project module for a theorem outside the strict list, `@[implemented_by]` outside the generated `T.ctorIdx` pairs (it checks each pair against the terms that Lean's generator produces), `@[extern]`, `@[export]`, and a constant named `f._unsafe_rec` (the name under which the compiler looks for the code of `f`) that is not a `partial` definition (by name and kind).
- The audit also requires that every imported module is either a project module (or the audit library `AxiomAudit`) loaded from the project's build directory or a module loaded from the toolchain's `lib/lean`. It recognizes the toolchain modules by the location of the file. It rejects every `@[init]` and `@[builtin_init]` entry of a project module.
- The audit reads the declarations as they are stored in the `.olean` files, so a theorem added with the Lean kernel check switched off (`set_option debug.skipKernelTC true`, `addDeclWithoutChecking`) can pass it.
- `scripts/AxiomsNeg.lean` (also run by CI) checks that forged and wrapped native axioms are rejected.

**Compiled-code dependencies**

- `scripts/NativeConsistency.lean` (also run by CI) follows the compiled-code dependencies: stored definition values, `@[csimp]` replacements, `@[implemented_by]` targets and `_unsafe_rec` implementations. It does not inspect the compiled code itself.
- It starts from the six checker entry points, that is, the four fast ones and the verified `checkProofBool` and `checkProofClaimBool` (the latter asks whether `proofClaim?` returns a given claim). It also starts from the terms that the application commands evaluate natively, with the arguments of the produced theorems, and from the fixed constants that the application commands pass.
- It checks that the constants reached contain no project `opaque` other than the `partial` certificate parsers (also when reached through their `_unsafe_rec` names), no project `@[extern]`, no project `@[implemented_by]` or `unsafe` definition other than the generated `T.ctorIdx` pairs, no project constant whose stored type names `IO`, `BaseIO`, `EIO` or `ST`, and no `unsafeBaseIO`, `unsafeIO` or `unsafeEIO`.
- Since a user term passed to an application command can contain any project constant, it also checks that every project `opaque` is made by `partial def`.
- For one UNSAT certificate it checks that native evaluation refuses the negation of an accepted check in three ways: directly, through a second read and through the parser.
- For that certificate and one BOUNDS certificate it checks that the `veripb_reflect` theorem states the text of the OPB file and that shadowing names, instances and notation in the user's file does not change the statement that `veripb_reflect` generates.

**Lean kernel replay**

- `scripts/replay.sh` (run by CI after the audit) rejects stored declarations of the project that the Lean kernel does not accept (other than `unsafe` and `partial` ones, which `leanchecker` skips). It replays the declarations of each project `.olean` file with `leanchecker`, one process per module.
- It fails if the build directory contains module-system part files (`.olean.server`, `.olean.private`), which `leanchecker` would replay in place of the `.olean`.
- It skips the root module `PBCatcher`, which only imports the other modules and which the audit requires to declare no constants.
- `scripts/replay_neg.sh` (also run by CI) checks that the replay rejects directories with a forged theorem, a planted part file, a foreign `.olean`, an unlisted project module and a module list without the root, and accepts an honest one.
- The replay takes the toolchain modules as given and runs the same Lean kernel as the build, so it is not an independent verifier, and it does not check the compiler state.

**Tripwire**

- `scripts/tripwire.sh` (also run by CI) searches the project sources for meta code that can change the environment, compiler state or Lean kernel checking (`run_meta`, `modifyEnv`, `initialize`, `[init`, `skipKernelTC`, `unsafe` and others). It detects the first use of such code but does not guarantee its absence.

**Not covered**

- The checks apply to the project as CI builds it from the tracked sources.
- The checks do not cover arbitrary code that runs at elaboration time in a project module (meta code can change the environment, compiler state or files). They also do not cover transient attribute changes. Lean accepts a second `attribute [implemented_by g] f`, so code compiled in between can use another target than the one in the final state that the audit reads. The checks also do not cover the toolchain itself (Lean kernel, compiler and the modules of the toolchain), the correspondence of the shared library to the sources beyond what the checks above test, or theorems that users produce in their own files.

**Trusted**

- The Lean compiler, the runtime and the core-library primitives (including the `implemented_by`/`extern` code of the core library) are trusted.
- The compiler is trusted to apply the seven `@[csimp]` rules as specified.
- For the theorems of `veripb_reflect` (see [Usage](../README.md#usage)), the specification `PBCatcher/OPBSpecCore.lean` (159 code lines, no imports) is trusted as the meaning of an OPB text, and each such theorem is about the text in its statement, not about a file on disk.
- For the application commands, the problem predicate in the statement and the definitions of its instances (such as `hasIndependentSet` and `paley`) are trusted as the meaning of the theorem. The encoding is not trusted: a bridge theorem proved in Lean derives the predicate from the checker's verdict on the encoded instance. The Ramsey predicates are stated through the pair-numbering function `edgeVar`, which is therefore part of the trusted definition.
- The certificate parser, which both checkers share, is not verified and needs no trust, since its `partial` functions are opaque to the logic and the soundness theorem applies to every parser output.
