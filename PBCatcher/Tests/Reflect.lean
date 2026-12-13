/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.ReflectCmd

/-!
# Reflection-based Checker Tests

Test the reflection-based checker on small OPB instances with VeriPB kernel
proofs: `veripb_reflect` (theorems about the OPB text, stated with the
predicates of `PBCatcher/OPBSpecCore.lean`; native evaluation of
`Fast.checkOPBBoolFast` or `Fast.checkOPBClaimBoolFast`) and, on a few
instances, `veripb_reflect_array` (theorems about the parsed constraint
array; native evaluation of the fast checker, rewritten to the verified
`checkProofBool`).
-/

namespace PBCatcher.Tests.Reflect

-- PHP(2,1): 2 vars, 3 constraints. Uses rup + pol.
veripb_reflect php21_reflect
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/php21_kernel.pbp"

-- Weakening semantics (VeriPB-checked proof): variable on both sides of the
-- operand, absent variable (no-op), coefficient above the degree (trivial),
-- removal from a two-block sum.
veripb_reflect weaken_cases_reflect
  "PBCatcher/Tests/data/weaken_cases.opb"
  "PBCatcher/Tests/data/weaken_cases_kernel.pbp"

-- rup semantics (VeriPB-checked proof): the target is normalized before
-- negation (complementary pair in the target), and a target with degree
-- above its coefficient sum (`rup >= 1`) is checked with the trivial
-- negation.
veripb_reflect rup_cases_reflect
  "PBCatcher/Tests/data/rup_cases.opb"
  "PBCatcher/Tests/data/rup_cases_kernel.pbp"

-- rup by unit propagation (accepted by VeriPB and CakePB): one weighted
-- constraint forces three literals at once; hints in propagation order with
-- an explicit `~` (once and twice). The rejected variants (reversed hints,
-- no `~`, no hints) are in Tests/Differential.
veripb_reflect rup_prop_reflect
  "PBCatcher/Tests/data/rup_prop.opb"
  "PBCatcher/Tests/data/rup_prop_kernel.pbp"

-- Input constraints and the pbc negation are normalized as in VeriPB and
-- CakePB (all three accepted by both): a duplicated literal in an input
-- constraint (`~x1 ~x1 ~x2 >= 1` propagates only as `2 ~x1 ~x2 >= 1`), a
-- complementary pair in an input constraint, and a pbc target with a
-- duplicated literal whose merged negation drives the subproof's rup.
veripb_reflect dup_reflect
  "PBCatcher/Tests/data/dup.opb"
  "PBCatcher/Tests/data/dup_kernel.pbp"

veripb_reflect dup_pair_reflect
  "PBCatcher/Tests/data/dup_pair.opb"
  "PBCatcher/Tests/data/dup_pair_kernel.pbp"

veripb_reflect dup_pbc_reflect
  "PBCatcher/Tests/data/dup_pbc.opb"
  "PBCatcher/Tests/data/dup_pbc_kernel.pbp"

-- Red subproof test: pigeon-hole variant with redundance-based strengthening.
-- Uses red/dom with explicit subproof (proofgoal #1 and proofgoal 1).
-- Tests: red rule, substitution parsing, goal verification, auto-satisfaction.
-- From VeriPB test suite: redundance_explicit_subproof.
veripb_reflect red_subproof_reflect
  "PBCatcher/Tests/data/red_subproof.opb"
  "PBCatcher/Tests/data/red_subproof_kernel.pbp"

-- Red variable swap test: symmetric formula with x1↔x2 swap.
-- Tests: auto-satisfied coverage (all constraints map to each other under swap).
veripb_reflect red_swap_reflect
  "PBCatcher/Tests/data/red_swap.opb"
  "PBCatcher/Tests/data/red_swap_kernel.pbp"

-- Red with constant substitution (x1 → 0): all 4 constraints affected,
-- 3 have trivially-contra goal negates, 2 need real subproofs.
veripb_reflect red_const_reflect
  "PBCatcher/Tests/data/red_const.opb"
  "PBCatcher/Tests/data/red_const_kernel.pbp"

-- Red with negated literal substitution (x1 → ~x2, x2 → ~x1):
-- complementary swap where all constraints auto-satisfy.
veripb_reflect red_neglit_reflect
  "PBCatcher/Tests/data/red_neglit.opb"
  "PBCatcher/Tests/data/red_neglit_kernel.pbp"

-- Red with a variable swap and a `#1` goal closed by pol (formerly a `dom`
-- proof with the same content; `dom` needs an order, which CakePB requires and
-- the checker does not support yet, so `dom` is rejected).
veripb_reflect red_basic_reflect
  "PBCatcher/Tests/data/red_basic.opb"
  "PBCatcher/Tests/data/red_basic_kernel.pbp"

-- Red as the last step (before the footer) with a witness on a fresh named
-- variable (`ext -> 1`), whose index is the largest of the proof: the
-- witness range check of `parseSubstPairs` against the checker's variable
-- count (the parser's bound `varBound`) accepts it.
veripb_reflect red_fresh_last_reflect
  "PBCatcher/Tests/data/red_fresh_last.opb"
  "PBCatcher/Tests/data/red_fresh_last_kernel.pbp"

-- A large `x<N>` (`x51`, index 50, below the formula's count 1 plus the 50
-- tokens of the proof) and a fresh named variable (`ext`), in both orders:
-- the fresh name gets index 51, which is below the parser's bound (one above
-- the largest `x<N>` index plus the number of tokens), so both are accepted
-- (VeriPB and CakePB too).
veripb_reflect fresh_large_x_xfirst_reflect
  "PBCatcher/Tests/data/fresh_large_x.opb"
  "PBCatcher/Tests/data/fresh_large_x_xfirst_kernel.pbp"

veripb_reflect fresh_large_x_namefirst_reflect
  "PBCatcher/Tests/data/fresh_large_x.opb"
  "PBCatcher/Tests/data/fresh_large_x_namefirst_kernel.pbp"

-- `x39` (index 38) is at or above the formula's count 1 plus the 37
-- tokens of the proof: rejected by the parser's index check (VeriPB and
-- CakePB accept it).
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect fresh_large_x_over_bad
  "PBCatcher/Tests/data/fresh_large_x.opb"
  "PBCatcher/Tests/data/fresh_large_x_over_kernel.pbp"

-- PHP(3,2): pigeonhole principle with symmetry-breaking via red rule.
-- Proof uses red to add x1≥1 (WLOG pigeon 1 goes to hole 1) with a cyclic
-- substitution (x1↔x3↔x5, x2↔x4↔x6), then derives contradiction via pol.
-- Elaborated from VeriPB test suite: redundance_explicit_subproof.
veripb_reflect php32_red_reflect
  "applications/php/php32.opb"
  "applications/php/php32_kernel.pbp"

-- UNSAT through `ia` from a contradictory source (VeriPB 3 test suite).
veripb_reflect implication_contradiction_source_reflect
  "PBCatcher/Tests/data/v3/implication_contradiction_source.opb"
  "PBCatcher/Tests/data/v3/implication_contradiction_source_kernel.pbp"

-- pol cuts from the VeriPB 3 test suite: variable-form division (`k c`),
-- normalized and variable-form mixed-integer rounding (`k n`, `k m`).
veripb_reflect variable_form_division_reflect
  "PBCatcher/Tests/data/v3/variable_form_division.opb"
  "PBCatcher/Tests/data/v3/variable_form_division_kernel.pbp"

veripb_reflect normalized_mir_cut_reflect
  "PBCatcher/Tests/data/v3/normalized_mir_cut.opb"
  "PBCatcher/Tests/data/v3/normalized_mir_cut_kernel.pbp"

veripb_reflect variable_form_mir_cut_reflect
  "PBCatcher/Tests/data/v3/variable_form_mir_cut.opb"
  "PBCatcher/Tests/data/v3/variable_form_mir_cut_kernel.pbp"

-- A constraint and the negation of one of its cuts (`3 c`, `4 n`, `3 m`;
-- Tests/data/polcut, accepted by VeriPB 3.0.1 and CakePB).
veripb_reflect polcut_unsat_c_reflect
  "PBCatcher/Tests/data/polcut/polcut_unsat_c.opb"
  "PBCatcher/Tests/data/polcut/polcut_unsat_c.pbp"

veripb_reflect polcut_unsat_n_reflect
  "PBCatcher/Tests/data/polcut/polcut_unsat_n.opb"
  "PBCatcher/Tests/data/polcut/polcut_unsat_n.pbp"

veripb_reflect polcut_unsat_m_reflect
  "PBCatcher/Tests/data/polcut/polcut_unsat_m.opb"
  "PBCatcher/Tests/data/polcut/polcut_unsat_m.pbp"

-- The same proof on the instance with an objective line (`min: +2 x1 -1 x2`):
-- `veripb_reflect` passes the parsed objective to the checker. Its normal form
-- `2 x1 + 1 ~x2 - 1` has constant -1, so the UNSAT conclusion is checked by the
-- claim entry point `Fast.checkOPBClaimBoolFast` with `.unsat`.
veripb_reflect php21_obj_reflect
  "PBCatcher/Tests/data/php21_obj.opb"
  "PBCatcher/Tests/data/php21_kernel.pbp"

/-! ## `conclusion UNSAT` on an objective with a nonzero constant

The UNSAT entry points (`checkProofBool`, `Fast.checkOPBBoolFast`) read the
objective with constant 0. When the normalized objective has another constant,
both commands check `conclusion UNSAT` with the claim entry point and the
file's constant, so `eobj` and `obju` must state the constant, as in VeriPB
and CakePB; the statement is `OPBUnsat` (`formulaUnsat`) as before. VeriPB
3.0.2 rejects every `conclusion UNSAT` on a file with an objective ("can only be
used without an objective"); CakePB accepts it. On `objconst_off7.opb`
(`min: 1 x1 7 ;`): without `eobj` (CakePB accepts), with `eobj 1 x1 7 ;`
(CakePB accepts), with `obju new 1 x1 7 : subproof qed;` (CakePB accepts). -/

veripb_reflect objconst_noeobj_reflect
  "PBCatcher/Tests/data/concl/objconst_off7.opb"
  "PBCatcher/Tests/data/concl/objconst_noeobj.pbp"

veripb_reflect objconst_eobj7_reflect
  "PBCatcher/Tests/data/concl/objconst_off7.opb"
  "PBCatcher/Tests/data/concl/objconst_eobj7.pbp"

veripb_reflect objconst_obju7_reflect
  "PBCatcher/Tests/data/concl/objconst_off7.opb"
  "PBCatcher/Tests/data/concl/objconst_obju7.pbp"

example := (objconst_eobj7_reflect : PBCatcher.OPBSpec.OPBUnsat _)

-- `eobj 1 x1 ;` leaves out the constant 7: rejected by both commands (VeriPB:
-- "The specified objective is not equal to the current objective"; CakePB:
-- "objective check failed"); before the routing rule both commands accepted it
-- through the UNSAT entry point.
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect objconst_eobj0_bad
  "PBCatcher/Tests/data/concl/objconst_off7.opb"
  "PBCatcher/Tests/data/concl/objconst_eobj0.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect_array objconst_eobj0_array_bad
  "PBCatcher/Tests/data/concl/objconst_off7.opb"
  "PBCatcher/Tests/data/concl/objconst_eobj0.pbp"

-- The constant can come from normalization: `min: -1 x1 ;` has the normal
-- form `1 ~x1 - 1`, and `eobj 1 ~x1 ;` (constant 0) is rejected (VeriPB:
-- "The specified objective is not equal to the current objective"; CakePB:
-- "objective check failed").
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect objconst_neg_eobj_noconst_bad
  "PBCatcher/Tests/data/concl/objconst_neg.opb"
  "PBCatcher/Tests/data/concl/objconst_neg_eobj_noconst.pbp"

-- Its accepted twin: `eobj -1 x1 ;`, the objective as written (CakePB accepts;
-- VeriPB passes the `eobj` step and rejects the UNSAT conclusion).
veripb_reflect objconst_neg_eobj_reflect
  "PBCatcher/Tests/data/concl/objconst_neg.opb"
  "PBCatcher/Tests/data/concl/objconst_neg_eobj.pbp"

-- `max: 1 x1 ;` on the same constraints: the parser negates the objective to
-- `-1 x1`, normal form `1 ~x1 - 1`. `eobj -1 x1 ;` is accepted (VeriPB passes
-- the `eobj` step and rejects the UNSAT conclusion), `eobj -1 x1 1 ;` is
-- rejected (VeriPB: "The specified objective is not equal to the current
-- objective"); CakePB cannot parse `max:`.
veripb_reflect objconst_max_eobj_reflect
  "PBCatcher/Tests/data/concl/objconst_max.opb"
  "PBCatcher/Tests/data/concl/objconst_max_eobj.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect objconst_max_eobj1_bad
  "PBCatcher/Tests/data/concl/objconst_max.opb"
  "PBCatcher/Tests/data/concl/objconst_max_eobj1.pbp"

/-! ## Conclusions SAT and BOUNDS

`veripb_reflect` registers a theorem matching the proof's conclusion. The
objective is the normalized min-form objective `objVal obj v + offset` (for
`max: f` the bounds are on `−f`). All accepted proofs below are accepted by
CakePB; VeriPB 3.0.1 rejects `vc6_bounds_ub_above` (ub above the best
value), `vc6_sat_obj` (SAT with an objective) and `allfalse_empty_hint`
(`conclusion SAT : ;`, no hint for VeriPB). The rejected variants are in
Tests/Differential (verified and fast checkers) and below (the command). -/

-- Minimum vertex cover of the 6-cycle with two chords: optimum 3.
veripb_reflect vc6_bounds_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/vc6_linear_kernel.pbp"

example := (vc6_bounds_reflect : PBCatcher.OPBSpec.OPBMinBounds _ (some 3) (some 3))

-- The same certificate with the statement about the parsed constraint array.
veripb_reflect_array vc6_bounds_array
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/vc6_linear_kernel.pbp"

-- Optimum 3, attained: `(∃ v, FormulaSat F v ∧ objVal obj v + 0 = 3) ∧
-- ∀ v, FormulaSat F v → 3 ≤ objVal obj v + 0`.
open PBCatcher.Reflect in
example := formulaBounds_optimum vc6_bounds_array

example := (vc6_bounds_array : PBCatcher.Reflect.formulaBounds _ _ 0 (some 3) (some 3))

-- The same proof with `soli ... : 3`, with the upper bound from the logged
-- solution, without an upper bound, and with an upper bound above the best.
veripb_reflect vc6_solval_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_solval_ok.pbp"

veripb_reflect vc6_bounds_nolits_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_bounds_nolits.pbp"

veripb_reflect vc6_bounds_noub_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_bounds_noub.pbp"

veripb_reflect vc6_bounds_ub_above_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_bounds_ub_above.pbp"

-- `conclusion UNSAT` after a logged solution of value 3: rejected (VeriPB
-- and CakePB too), and `BOUNDS INF` on the same database likewise.
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_fakeunsat_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/vc6_fakeunsat_kernel.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_inf_after_soli_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_inf_after_soli.pbp"

-- SAT with a solution, on an instance with an objective.
veripb_reflect vc6_sat_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_sat_obj.pbp"

-- Objective with offset: min: -2 x1 -2 x2 -2 x3 (terms 2 ~x1 + 2 ~x2 + 2 ~x3,
-- offset -6), optimum -2; `soli x1 ~x2 ~x3 : -2`.
veripb_reflect off3_reflect
  "PBCatcher/Tests/data/concl/off3.opb"
  "PBCatcher/Tests/data/concl/off3_ok.pbp"

example := (off3_reflect : PBCatcher.OPBSpec.OPBMinBounds _ (some (-2)) (some (-2)))

-- Unsatisfiable instance with an objective: `BOUNDS INF : id INF` and a
-- (vacuous) finite lower bound.
veripb_reflect php21_obj_inf_reflect
  "PBCatcher/Tests/data/php21_obj.opb"
  "PBCatcher/Tests/data/concl/php21_obj_inf.pbp"

veripb_reflect php21_obj_lb_reflect
  "PBCatcher/Tests/data/php21_obj.opb"
  "PBCatcher/Tests/data/concl/php21_obj_lb.pbp"

-- `BOUNDS INF` on a formula without an objective: no statement about the
-- OPB text is offered (`OPBMinBounds`/`OPBMaxBounds` need an objective);
-- `veripb_reflect_array` states it about the array (objective `[]`, offset 0).
/--
error: veripb_reflect: a BOUNDS conclusion about a formula without an objective has no statement about the OPB text; use veripb_reflect_array
-/
#guard_msgs in
veripb_reflect php21_noobj_inf_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_obj_inf.pbp"

veripb_reflect_array php21_noobj_inf_array
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_obj_inf.pbp"

example := (php21_noobj_inf_array : PBCatcher.Reflect.formulaBounds _ [] 0 none none)

-- Negative control: a certificate for another formula yields no theorem.
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_php21_cert_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/php21_kernel.pbp"

-- The size limit on the OPB text of a statement.
/--
error: veripb_reflect: the OPB file has 98 bytes, above the limit of 90 bytes for a text in a theorem statement; raise it with the argument `(maxOPBBytes := 98)` after the file names, or use `veripb_reflect_array` (theorem about the parsed constraint array)
-/
#guard_msgs in
veripb_reflect php21_limit_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/php21_kernel.pbp" (maxOPBBytes := 90)

veripb_reflect php21_limit_reflect
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/php21_kernel.pbp" (maxOPBBytes := 98)

-- SAT: a listed solution, and a logged solution.
veripb_reflect sat3_hint_reflect
  "PBCatcher/Tests/data/concl/sat3.opb"
  "PBCatcher/Tests/data/concl/sat3_hint.pbp"

veripb_reflect sat3_sol_reflect
  "PBCatcher/Tests/data/concl/sat3.opb"
  "PBCatcher/Tests/data/concl/sat3_sol.pbp"

-- `conclusion SAT : ;` is the all-false assignment (as in CakePB), here a
-- solution of `~x1 + ~x2 >= 1`.
veripb_reflect allfalse_empty_hint_reflect
  "PBCatcher/Tests/data/concl/allfalse.opb"
  "PBCatcher/Tests/data/concl/allfalse_empty_hint.pbp"

example := (allfalse_empty_hint_reflect : PBCatcher.OPBSpec.OPBSatisfiable _)

-- VeriPB 3 test suite: BOUNDS INF, SAT after sol, bounds with offsets and a
-- max: objective (the bounds refer to its negation).
veripb_reflect conclusion_BOUNDS_infeasible_reflect
  "PBCatcher/Tests/data/v3/conclusion_BOUNDS_infeasible.opb"
  "PBCatcher/Tests/data/v3/conclusion_BOUNDS_infeasible_kernel.pbp"

example := (conclusion_BOUNDS_infeasible_reflect :
  PBCatcher.OPBSpec.OPBMinBounds _ none none)

veripb_reflect conclusion_SAT_sol_in_proof_reflect
  "PBCatcher/Tests/data/v3/conclusion_SAT_sol_in_proof.opb"
  "PBCatcher/Tests/data/v3/conclusion_SAT_sol_in_proof_kernel.pbp"

veripb_reflect solution_logging_optional_value_reflect
  "PBCatcher/Tests/data/v3/solution_logging_optional_value.opb"
  "PBCatcher/Tests/data/v3/solution_logging_optional_value_kernel.pbp"

veripb_reflect solution_logging_max_objective_reflect
  "PBCatcher/Tests/data/v3/solution_logging_max_objective.opb"
  "PBCatcher/Tests/data/v3/solution_logging_max_objective_kernel.pbp"

-- `max: 2 x1 + 2 x2 + 2 x3`: the maximum of the objective is 2. The
-- certificate's bounds -2, -2 are on the negated objective, which is
-- `2 ~x1 + 2 ~x2 + 2 ~x3 - 6` in min form (the array statement below).
example := (solution_logging_max_objective_reflect :
  PBCatcher.OPBSpec.OPBMaxBounds _ (some 2) (some 2))

veripb_reflect_array solution_logging_max_objective_array
  "PBCatcher/Tests/data/v3/solution_logging_max_objective.opb"
  "PBCatcher/Tests/data/v3/solution_logging_max_objective_kernel.pbp"

example := (solution_logging_max_objective_array :
  PBCatcher.Reflect.formulaBounds _ _ (-6) (some (-2)) (some (-2)))

-- `obji -2` asserts the value -2 without a solution: it gives the lower
-- bound (the asserted value lowers the threshold and its constraint is
-- used in the derivation); the upper bound needs the conclusion solution.
veripb_reflect objective_improving_reflect
  "PBCatcher/Tests/data/v3/objective_improving.opb"
  "PBCatcher/Tests/data/v3/objective_improving_kernel.pbp"

example := (objective_improving_reflect :
  PBCatcher.OPBSpec.OPBMinBounds _ (some (-2)) (some (-2)))

-- `obji` without a witnessed solution: lower bound only.
veripb_reflect obji3_lb_reflect
  "PBCatcher/Tests/data/concl/obji3.opb"
  "PBCatcher/Tests/data/concl/obji3_lb.pbp"

example := (obji3_lb_reflect :
  PBCatcher.OPBSpec.OPBMinBounds _ (some (-2)) none)

-- Rejected after `obji` (VeriPB and CakePB too): a finite upper bound
-- without a solution, UNSAT, SAT without a solution, INF lower bound.
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect obji3_ub_nowit_bad
  "PBCatcher/Tests/data/concl/obji3.opb"
  "PBCatcher/Tests/data/concl/obji3_ub_nowit.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect obji3_unsat_bad
  "PBCatcher/Tests/data/concl/obji3.opb"
  "PBCatcher/Tests/data/concl/obji3_unsat.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect obji3_sat_nowit_bad
  "PBCatcher/Tests/data/concl/obji3.opb"
  "PBCatcher/Tests/data/concl/obji3_sat_nowit.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect obji3_lb_inf_bad
  "PBCatcher/Tests/data/concl/obji3.opb"
  "PBCatcher/Tests/data/concl/obji3_lb_inf.pbp"

-- `obju new`/`diff` with core-only subproofs and `eobj`: the bounds are
-- about the original objective (`conclusion_BOUNDS_objective_change` ends
-- with the objective `1 ~x4 2` and a witness evaluated on the original).
veripb_reflect objective_update_subproof_reflect
  "PBCatcher/Tests/data/v3/objective_update_subproof.opb"
  "PBCatcher/Tests/data/v3/objective_update_subproof_kernel.pbp"

veripb_reflect objective_update_diff_check_reflect
  "PBCatcher/Tests/data/v3/objective_update_diff_check.opb"
  "PBCatcher/Tests/data/v3/objective_update_diff_check_kernel.pbp"

veripb_reflect objective_update_diff_reflect
  "PBCatcher/Tests/data/v3/objective_update_diff.opb"
  "PBCatcher/Tests/data/v3/objective_update_diff_kernel.pbp"

veripb_reflect conclusion_BOUNDS_objective_change_reflect
  "PBCatcher/Tests/data/v3/conclusion_BOUNDS_objective_change.opb"
  "PBCatcher/Tests/data/v3/conclusion_BOUNDS_objective_change_kernel.pbp"

example := (conclusion_BOUNDS_objective_change_reflect :
  PBCatcher.OPBSpec.OPBMinBounds _ (some 2) (some 2))

-- Rejected (CakePB too): an `obju` goal without proofgoal that is not
-- trivial, a wrong new objective, an `eobj` that does not match.
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect ou3_obju_missing2_bad
  "PBCatcher/Tests/data/concl/ou3.opb"
  "PBCatcher/Tests/data/concl/ou3_obju_missing2.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect ou3_obju_wrongobj_bad
  "PBCatcher/Tests/data/concl/ou3.opb"
  "PBCatcher/Tests/data/concl/ou3_obju_wrongobj.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect ou3_eobj_bad
  "PBCatcher/Tests/data/concl/ou3.opb"
  "PBCatcher/Tests/data/concl/ou3_eobj_bad.pbp"

-- Output claims are accepted as footers under CakePB's bound-side
-- conditions; the theorem is the conclusion's and the info message says
-- that the claim about the output formula is not certified.
/--
info: Registered PBCatcher.Tests.Reflect.optimization_output_reflect : OPBMinBounds, 2 ≤ min ≤ 2 (statement about the OPB text) [output claim EQUIOPTIMAL FILE not certified] (checked via reflection)
-/
#guard_msgs in
veripb_reflect optimization_output_reflect
  "PBCatcher/Tests/data/v3/optimization_output_opposing_lits_objective.opb"
  "PBCatcher/Tests/data/v3/optimization_output_opposing_lits_objective_kernel.pbp"

veripb_reflect vc6_out_equiopt_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_out_equiopt.pbp"

-- The UNSAT path (`checkProofBool`) accepts the same footers.
/--
info: Registered PBCatcher.Tests.Reflect.php21_out_derivable_reflect : OPBUnsat (statement about the OPB text) [output claim DERIVABLE FILE not certified] (checked via reflection)
-/
#guard_msgs in
veripb_reflect php21_out_derivable_reflect
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_out_derivable.pbp"

veripb_reflect sat3_out_equisat_sol_reflect
  "PBCatcher/Tests/data/concl/sat3.opb"
  "PBCatcher/Tests/data/concl/sat3_out_equisat_sol.pbp"

-- EQUIOPTIMAL after a plain `delc` (checked deletion off) and `IMPLICIT`
-- outputs are rejected.
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_out_equiopt_delc_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_out_equiopt_delc.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_out_implicit_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_out_implicit.pbp"

-- `deld` inside the `obju` subproof is rejected by `isLStep`, as `deld` in
-- every subproof (VeriPB and CakePB reject this one too).
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect ou3_obju_deld_bad
  "PBCatcher/Tests/data/concl/ou3.opb"
  "PBCatcher/Tests/data/concl/ou3_obju_deld.pbp"

-- After a plain `delc` (checked deletion off) logged solutions are no
-- witnesses (VeriPB and CakePB too): the conclusion needs the solution.
veripb_reflect vc6_ub_after_delc_wit_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_ub_after_delc_wit.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_ub_after_delc_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_ub_after_delc.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect sat3_sol_after_delc_bad
  "PBCatcher/Tests/data/concl/sat3.opb"
  "PBCatcher/Tests/data/concl/sat3_sol_after_delc.pbp"

-- Rejected by the command (and by VeriPB and CakePB): wrong lower bound,
-- wrong upper bound, wrong solution value, finite upper bound without a
-- solution, SAT with a non-solution.
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_lb_too_high_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_lb_too_high.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_ub_low_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_ub_low.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_solval_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_solval_bad.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect off3_solval_bad
  "PBCatcher/Tests/data/concl/off3.opb"
  "PBCatcher/Tests/data/concl/off3_solval_nooffset.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect php21_obj_lb_ub_bad
  "PBCatcher/Tests/data/php21_obj.opb"
  "PBCatcher/Tests/data/concl/php21_obj_lb_ub.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect sat3_bad
  "PBCatcher/Tests/data/concl/sat3.opb"
  "PBCatcher/Tests/data/concl/sat3_bad.pbp"

-- `conclusion SAT : ;` and an upper bound `ub : ;` read as the all-false
-- assignment, which is no solution here (CakePB rejects too; VeriPB
-- rejects the SAT proof, no solution logged, and accepts the BOUNDS proof,
-- where it uses the logged solution).
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect sat3_empty_hint_bad
  "PBCatcher/Tests/data/concl/sat3.opb"
  "PBCatcher/Tests/data/concl/sat3_empty_hint.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect vc6_ub_empty_hint_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/concl/vc6_ub_empty_hint.pbp"

-- Footer placement: the conclusion must be the last step, directly after
-- `output NONE`, and the only one (rejected by VeriPB and CakePB too).
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect php21_concl_before_output_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_concl_before_output.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect php21_concl_no_output_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_concl_no_output.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect php21_concl_twice_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_concl_twice.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect php21_concl_not_last_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_concl_not_last.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect sat3_concl_before_output_bad
  "PBCatcher/Tests/data/concl/sat3.opb"
  "PBCatcher/Tests/data/concl/sat3_concl_before_output.pbp"

-- Header: the formula line `f N ;` must follow the version line and occur
-- nowhere else (CakePB rejects these three proofs too; VeriPB 3.0.2 accepts
-- the first and the third and rejects the second, where N is not the
-- current number of constraints). The proofs are php21_kernel.pbp without
-- `f 3;`, with a second `f 3;` after the first `rup`, and with `f 3;` twice
-- at the start.
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect php21_no_f_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_no_f.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect php21_f_late_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_f_late.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect php21_f_twice_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/concl/php21_f_twice.pbp"

/-! ## Solution logging (`soli`) and the optimization invariant

The checker runs step by step, the verified `execStepsFuel` and the fast
`Fast.execFStepsFuel` side by side; `runBoth` returns the index of the first
rejected step (it must be the same for both) or the final best value. -/

open PBCatcher.Reflect in
/-- Run both step loops on an OPB file (with its objective) and a kernel
proof. Returns `.error k` if step `k` is rejected, otherwise the verified
final state; throws if the two checkers disagree. -/
def runBoth (opbPath proofPath : String) : IO (Except Nat BoolCheckState) := do
  let opbStr ← IO.FS.readFile opbPath
  let proofStr ← IO.FS.readFile proofPath
  let inst ← match PBCatcher.parseOPBNamed opbStr with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"OPB parse error: {e}")
  let proof ← match PBCatcher.parseVeriPBProofWith
      (PBCatcher.VarTable.ofList inst.names inst.numVars) proofStr with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"proof parse error: {e}")
  let obj : Objective := match inst.objective with
    | some o => o.terms
    | none => []
  let constrs := inst.constrs
  -- the variable count of `checkProofBool`: the parser's bound
  let numVars ← match PBCatcher.parseInit
      (PBCatcher.VarTable.ofList inst.names inst.numVars) proofStr with
    | .ok init => pure init.varBound
    | .error e => throw (IO.userError s!"proof parse error: {e}")
  let steps := proof.steps.toList
  let fuel := pbcDepth steps + 1
  let mut st := BoolCheckState.fromConstrs constrs numVars obj
  let mut ft := Fast.FBoolCheckState.fromConstrs constrs numVars obj
  let mut k := 0
  for step in steps do
    match execStepsFuel fuel st [step], Fast.execFStepsFuel fuel ft [step] with
    | some s, some f =>
      if s.best != f.best || s.nextId != f.nextId then
        throw (IO.userError s!"{proofPath}: state differs at step {k}")
      st := s
      ft := f
    | none, none => return .error k
    | _, _ => throw (IO.userError s!"{proofPath}: acceptance differs at step {k}")
    k := k + 1
  if hasUnsatConclusion proof.steps st != Fast.hasFUnsatConclusion proof.steps ft then
    throw (IO.userError s!"{proofPath}: conclusion differs")
  return .ok st

open PBCatcher.Reflect in
#eval show IO Unit from do
  let d := "PBCatcher/Tests/data/"
  -- Minimum vertex cover of a 6-cycle with two chords (optimum 3), RoundingSat
  -- linear search, elaborated by VeriPB: f, rup, soli, pol, deld, output,
  -- conclusion BOUNDS. Every step is accepted; the logged solution has
  -- value 3, `soli` allocates id 10, and id 11 is the contradiction that
  -- certifies the lower bound. `vc6_sol_soli` is the same proof with a plain
  -- `sol` of value 4 before the `soli`: `sol` adds no constraint, so the ids
  -- are unchanged, and the best value drops from 4 to 3.
  for n in ["vc6_linear", "vc6_sol_soli"] do
    match ← runBoth (d ++ "vc6.opb") (d ++ n ++ "_kernel.pbp") with
    | .error k => throw (IO.userError s!"{n}: step {k} rejected")
    | .ok s =>
      unless s.best == some 3 && s.nextId == 16 do
        throw (IO.userError s!"{n}: unexpected final state")
      unless (s.db[11]?.map fun c => c.isContra) == some true do
        throw (IO.userError s!"{n}: id 11 is not a contradiction")
  -- The logged solution violates the original constraint x1 + x2 >= 1.
  match ← runBoth (d ++ "vc6.opb") (d ++ "vc6_badsol_kernel.pbp") with
  | .error 2 => pure ()
  | _ => throw (IO.userError "vc6_badsol: soli not rejected at step 2")
  -- With a logged solution, a contradiction proves a bound, not UNSAT: every
  -- step is accepted, the UNSAT conclusion is not.
  match ← runBoth (d ++ "vc6.opb") (d ++ "vc6_fakeunsat_kernel.pbp") with
  | .ok s =>
    let proofStr ← IO.FS.readFile (d ++ "vc6_fakeunsat_kernel.pbp")
    let steps ← match PBCatcher.parseVeriPBProof proofStr with
      | .ok p => pure p.steps
      | .error e => throw (IO.userError s!"vc6_fakeunsat: proof parse error: {e}")
    if hasUnsatConclusion steps s then
      throw (IO.userError "vc6_fakeunsat: UNSAT conclusion accepted")
  | .error k => throw (IO.userError s!"vc6_fakeunsat: step {k} rejected")
  -- `vc6_fakeunsat` with `soli` replaced by a plain `sol` (value 4) and the
  -- ids after it decremented by one. The contradiction of `vc6_fakeunsat`
  -- used the improvement constraint of `soli` (id 10), which a plain `sol`
  -- does not add: the `pol` at step 3 references the missing id 10, so both
  -- checkers reject there (VeriPB too). A satisfiable formula has no sound
  -- contradiction without an improvement constraint, so this test exercises
  -- the `sol` branch, not the UNSAT guard.
  match ← runBoth (d ++ "vc6.opb") (d ++ "vc6_sol_unsat_kernel.pbp") with
  | .error 3 => pure ()
  | _ => throw (IO.userError "vc6_sol_unsat: pol on the missing id 10 not rejected at step 3")
  -- Solution logging inside a pbc subproof is rejected (positive control:
  -- the same pbc without soli, soli afterwards).
  match ← runBoth (d ++ "vc6.opb") (d ++ "vc6_pbcsol_kernel.pbp") with
  | .error 1 => pure ()
  | _ => throw (IO.userError "vc6_pbcsol: pbc with soli not rejected")
  match ← runBoth (d ++ "vc6.opb") (d ++ "vc6_pbcok_kernel.pbp") with
  | .ok s =>
    unless s.best == some 3 && s.nextId == 13 do
      throw (IO.userError "vc6_pbcok: unexpected final state")
  | .error k => throw (IO.userError s!"vc6_pbcok: step {k} rejected")
  -- A red witness that touches an objective variable needs the objective
  -- goal `#2` (x1 - x2 >= 0 here): this proof has no `proofgoal #2` and `¬C`
  -- does not imply it, so the step is rejected (CakePB too; VeriPB proves
  -- the goal by RUP because this formula is unsatisfiable). Without the
  -- objective the same proof is accepted (`red_swap_reflect` above).
  match ← runBoth (d ++ "red_swap_obj.opb") (d ++ "red_swap_kernel.pbp") with
  | .error 1 => pure ()
  | _ => throw (IO.userError "red_swap_obj: red touching the objective not rejected")
  match ← runBoth (d ++ "red_swap.opb") (d ++ "red_swap_kernel.pbp") with
  | .ok _ => pure ()
  | .error k => throw (IO.userError s!"red_swap: step {k} rejected")
  -- Solution logging inside a red proof goal is rejected. The red step adds
  -- the edge constraint x1 + x2 >= 1 with an empty witness (every vc6
  -- variable is in the objective); its goal #1 is closed by pol. Positive
  -- control: the same proof without the soli in the goal, followed by the
  -- vc6_linear derivation with ids shifted by 4 (VeriPB accepts it).
  match ← runBoth (d ++ "vc6.opb") (d ++ "vc6_redsol_kernel.pbp") with
  | .error 1 => pure ()
  | _ => throw (IO.userError "vc6_redsol: red goal with soli not rejected")
  match ← runBoth (d ++ "vc6.opb") (d ++ "vc6_redok_kernel.pbp") with
  | .ok s =>
    unless s.best == some 3 && s.nextId == 20 do
      throw (IO.userError "vc6_redok: unexpected final state")
  | .error k => throw (IO.userError s!"vc6_redok: step {k} rejected")
  IO.println "solution logging tests OK"

/-! ## The claim read from the end of the certificate

The commands first evaluate the checker with the claim of the certificate's
last `conclusion` statement (`scanConclusion?`) and run the code of version
0.8.0 if the scan finds none (or reaches its byte budget, or reads a bound
token longer than `maxBoundTokenBytes`) or the checker rejects the claim. The
statements below are those of version 0.8.0. So are the proof terms, except in
known difference (a), and the messages, except in known difference (b); both
are listed in the module docstring of `PBCatcher/ReflectCmd.lean` ((a) entry
point when the last line that starts,
after blanks, with `conclusion` is a body line that continues after blanks with
`UNSAT`, as a variable `conclusionUNSAT...` or variables `conclusion` and
`UNSAT...` in a `pol` step, and the real `conclusion` token does not start its
line; (b) output-claim note when another line starts with `output`), which the
tests below pin. -/

section ClaimScan
open PBCatcher.Reflect (scanConclusion? maxBoundTokenBytes outputClaimNote lastConclusionIsUnsat
  Claim)

/-- The claim that `scanConclusion?` reads (default budget). -/
private def scanClaim? (t : String) : Option Claim := (scanConclusion? t).map (·.claim)

-- the scanner on texts: UNSAT, SAT with and without a solution, BOUNDS with
-- and without the `: id` hint and a solution, `INF`, signs, a statement over
-- several lines with comments, a `;` and the word `conclusion` in comments
#guard scanClaim? "output NONE ;\nconclusion UNSAT : 6;\nend pseudo-Boolean proof;\n" == some .unsat
#guard scanClaim? "output NONE ;\nconclusion SAT;\nend pseudo-Boolean proof;" == some .sat
#guard scanClaim? "output NONE ;\nconclusion SAT : x1 ~x2 ;\nend pseudo-Boolean proof;" == some .sat
#guard scanClaim? "output NONE ;\nconclusion BOUNDS INF : 6 INF;\nend pseudo-Boolean proof;" ==
  some (.bounds none none)
#guard scanClaim? "output NONE ;\nconclusion BOUNDS -2 : 6 -2 : x1 ~x2;\nend pseudo-Boolean proof;" ==
  some (.bounds (some (-2)) (some (-2)))
#guard scanClaim? "output NONE ;\nconclusion BOUNDS +3 5 ;\nend pseudo-Boolean proof;" ==
  some (.bounds (some 3) (some 5))
#guard scanClaim? "output NONE ;\nconclusion BOUNDS 3 : 11 INF : ;\nend pseudo-Boolean proof;" ==
  some (.bounds (some 3) none)
#guard scanClaim?
    "output NONE ; % x ;\nconclusion % conclusion UNSAT ;\n BOUNDS 3\n : 11\n 4 ;  % ; ;\n\nend pseudo-Boolean proof;\n\n" ==
  some (.bounds (some 3) (some 4))
#guard scanClaim? "output NONE ; conclusion SAT ; end pseudo-Boolean proof ;" == some .sat
#guard scanClaim? "output NONE ;\r\nconclusion UNSAT : 6;\r\nend pseudo-Boolean proof;\r\n" ==
  some .unsat
#guard scanClaim? "\toutput\tNONE\t;\n\tconclusion\tSAT\t;\n\tend pseudo-Boolean proof\t;\n" ==
  some .sat
-- no claim: `conclusion NONE`, a bad bound, too few statements, no conclusion
#guard scanClaim? "output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof;" == none
#guard scanClaim? "output NONE ;\nconclusion BOUNDS -INF : 6 INF;\nend pseudo-Boolean proof;" == none
#guard scanClaim? "conclusion SAT ;\nend pseudo-Boolean proof;" == none
#guard scanClaim? "f 2 ;\noutput NONE ;\nend pseudo-Boolean proof;" == none
#guard scanClaim? "" == none

-- a bound token of `maxBoundTokenBytes` bytes is read, a longer one gives no
-- claim (the command then takes the path of version 0.8.0)
#guard scanClaim? ("output NONE ;\nconclusion BOUNDS " ++ "".pushn '7' maxBoundTokenBytes ++
    " : 6 INF ;\nend pseudo-Boolean proof;") ==
  some (.bounds (some 7777777777777777777777777777777777777777) none)
#guard scanClaim? ("output NONE ;\nconclusion BOUNDS -" ++ "".pushn '7' maxBoundTokenBytes ++
    " : 6 INF ;\nend pseudo-Boolean proof;") == none
#guard scanClaim? ("output NONE ;\nconclusion BOUNDS 3 : 6 " ++ "".pushn '7' (maxBoundTokenBytes + 1) ++
    " ;\nend pseudo-Boolean proof;") == none

-- the byte budget: the scan reads the conclusion and the statement before it,
-- back to the `;` before that statement; 56 bytes here
#guard (scanConclusion? "output NONE ;\nconclusion SAT ;\nend pseudo-Boolean proof;" 56).isSome
#guard (scanConclusion? "output NONE ;\nconclusion SAT ;\nend pseudo-Boolean proof;" 55).isNone
#guard (scanConclusion? "output NONE ;\nconclusion SAT ;\nend pseudo-Boolean proof;" 20).isNone
-- the default budget (4 MiB): a comment of that size before the footer is not
-- read, one between `output` and `conclusion` exhausts the budget
#guard (scanConclusion? ("%" ++ "".pushn 'a' (4 * 1024 * 1024) ++
    "\nf 1 ;\noutput NONE ;\nconclusion SAT ;\nend pseudo-Boolean proof;")).isSome
#guard (scanConclusion? ("f 1 ;\noutput NONE ;\n%" ++ "".pushn 'a' (4 * 1024 * 1024) ++
    "\nconclusion SAT ;\nend pseudo-Boolean proof;")).isNone

-- footers of the accepted form (one statement per line, several lines,
-- comments, an output claim, `output ... CONSTRAINTS` over several lines,
-- output and conclusion on one line): the claim is the listed one, the note
-- is the one of version 0.8.0 (`outputClaimNote`), and the UNSAT entry point
-- is chosen exactly when the rule of version 0.8.0 (`lastConclusionIsUnsat`)
-- holds (objective constant 0)
#guard [ ("f 2 ;\noutput NONE ;\nconclusion UNSAT : 6;\nend pseudo-Boolean proof;\n", Claim.unsat),
    ("f 2 ;\noutput EQUIOPTIMAL FILE;\nconclusion BOUNDS 3 : 11 3;\nend pseudo-Boolean proof;",
      .bounds (some 3) (some 3)),
    ("f 2 ;\n  output DERIVABLE FILE ; \r\nconclusion SAT;\nend pseudo-Boolean proof;", .sat),
    ("f 2 ;\noutput NONE ; conclusion UNSAT : 6;\nend pseudo-Boolean proof;", .unsat),
    ("f 2 ; output NONE ;\nconclusion UNSAT : 6;\nend pseudo-Boolean proof;", .unsat),
    ("f 2 ; output EQUISATISFIABLE FILE ;\n conclusion UNSAT : 6;\nend pseudo-Boolean proof;", .unsat),
    ("f 2 ;\noutput NONE ;\nconclusion\n UNSAT : 6 % c\n;\nend pseudo-Boolean proof;", .unsat),
    ("f 2 ;\noutput NONE ;\n% conclusion UNSAT ;\n  conclusion UNSAT : 6 ; % x ;\nend\npseudo-Boolean proof ;\n\n",
      .unsat),
    ("f 2 ;\noutput EQUIOPTIMAL CONSTRAINTS opb min: 1 x1 ;\n 1 x1 >= 1 ;\n 1 x2 >= 1 ;\nend opb ;\nconclusion BOUNDS 1 : 4 1 ;\nend pseudo-Boolean proof;",
      .bounds (some 1) (some 1)),
    ("output PERMUTATION 1 2 ;\nconclusion SAT ;\nend pseudo-Boolean proof;", .sat) ].all
  fun (t, c) => match scanConclusion? t with
    | some r => r.claim == c && r.note == outputClaimNote t &&
        (r.claim == .unsat && r.lineUnsat) == lastConclusionIsUnsat t
    | none => false
-- both outcomes of the rule of version 0.8.0 occur among these footers
#guard (["f 2 ;\noutput NONE ;\nconclusion UNSAT : 6;\nend pseudo-Boolean proof;\n",
    "f 2 ;\noutput NONE ; conclusion UNSAT : 6;\nend pseudo-Boolean proof;",
    "f 2 ; output NONE ;\nconclusion UNSAT : 6;\nend pseudo-Boolean proof;",
    "f 2 ;\noutput NONE ;\nconclusion\n UNSAT : 6 % c\n;\nend pseudo-Boolean proof;"].map
  lastConclusionIsUnsat) == [true, false, true, false]


-- region cuts: blanks move the decisive `;` over every position relative to the
-- cuts of the first regions (64, 128, 256 bytes). Blanks before `end` move the
-- `;` of `output` (the third-last; missing it gives no claim); blanks before
-- `output` move the `;` of `f 1` (the end of the statement before; missing it
-- reads the note of the line `outputx 1 ;`, finding it gives none, since the
-- `output` token does not start its line)
private def cutText (i j : Nat) : String :=
  "outputx 1 ;\nf 1 ;" ++ "".pushn ' ' i ++ "output NONE ;\nconclusion SAT ;\n" ++
    "".pushn ' ' j ++ "end pseudo-Boolean proof;"
#guard ((List.range 300).map (cutText 0)).all fun t =>
  match scanConclusion? t with
  | some r => r.claim == .sat && r.note == "" | none => false
#guard ((List.range 300).map (cutText · 0)).all fun t =>
  match scanConclusion? t with
  | some r => r.claim == .sat && r.note == "" | none => false
-- a text without a line break, longer than the first region: read after the
-- region length doubled to the start of the text; with the budget one byte
-- short (`lo > 0` inside the only line) no claim
private def oneLine : String :=
  "output NONE ; conclusion SAT ; " ++ "".pushn ' ' 100 ++ "end pseudo-Boolean proof;"
#guard scanClaim? oneLine == some .sat
#guard (scanConclusion? oneLine (oneLine.utf8ByteSize - 1)).isNone
-- `lo > 0` at a line start: the line that starts at `lo` is not read (byte
-- `lo - 1` is not read), so the budget must reach one byte further
#guard (scanConclusion? "f 1 ;\noutput NONE ;\nconclusion SAT ;\nend pseudo-Boolean proof;" 62).isSome
#guard (scanConclusion? "f 1 ;\noutput NONE ;\nconclusion SAT ;\nend pseudo-Boolean proof;" 56).isNone
-- known difference (a) with variables `conclusion` and `UNSAT` in a `pol` step:
-- the rule of version 0.8.0 holds, the scan reads `.unsat` with `lineUnsat`
-- false, so the claim entry point is used
#guard let t := "f 2 ;\npol 1\nconclusion UNSAT + + ;\noutput NONE ; conclusion UNSAT : 6 ;\nend pseudo-Boolean proof;"
  lastConclusionIsUnsat t &&
    (scanConclusion? t).map (fun r => (r.claim == .unsat, r.lineUnsat)) == some (true, false)
-- long lines (regressions of a scan quadratic in the line length; each of these
-- takes under 0.5 s): one line of `a ` tokens before `; conclusion SAT ; y ;`
-- (no output statement, so the note search reads the whole line), and
-- `output DERIVABLE CONSTRAINTS` with one long constraint line, at 100 kB and
-- 1 MB; one line of 4 MiB and more (budget exhausted)
private def rep (k : Nat) (u : String) : String := String.join (List.replicate k u)
private def longA (bytes : Nat) : String := rep (bytes / 2) "a " ++ "; conclusion SAT ; y ;"
private def longC (bytes : Nat) : String :=
  "f 1 ;\noutput DERIVABLE CONSTRAINTS opb min: 1 x1 ;\n 1 x1 " ++ rep (bytes / 5) "1 x2 " ++
    ">= 1 ;\nend opb ;\nconclusion SAT ;\nend pseudo-Boolean proof;"
#guard [100000, 1000000].all fun m =>
  (match scanConclusion? (longA m) with
    | some r => r.claim == .sat && r.note == "" | none => false) &&
  (let t := longC m
   match scanConclusion? t with
    | some r => r.claim == .sat && r.note == outputClaimNote t &&
        r.note == " [output claim DERIVABLE CONSTRAINTS opb min: 1 x1 not certified]"
    | none => false)
#guard (scanConclusion? (longA (4 * 1024 * 1024 + 100))).isNone

end ClaimScan

-- Comments (with `;` and the word `conclusion`) before and after the
-- conclusion, blank lines before `end` and at the end of the text.
veripb_reflect scan_sat3_comments_reflect
  "PBCatcher/Tests/data/concl/sat3.opb"
  "PBCatcher/Tests/data/scan/sat3_comments.pbp"

example := (scan_sat3_comments_reflect : PBCatcher.OPBSpec.OPBSatisfiable _)

-- A conclusion over several lines, with the `: id` hint, a comment and a solution.
veripb_reflect scan_vc6_multiline_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/scan/vc6_multiline.pbp"

example := (scan_vc6_multiline_reflect : PBCatcher.OPBSpec.OPBMinBounds _ (some 3) (some 3))

veripb_reflect_array scan_vc6_multiline_array
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/scan/vc6_multiline.pbp"

example := (scan_vc6_multiline_array : PBCatcher.Reflect.formulaBounds _ _ 0 (some 3) (some 3))

-- `max:` objective, bounds over two lines: the statement is about `f`, not `-f`.
veripb_reflect scan_max_multiline_reflect
  "PBCatcher/Tests/data/v3/solution_logging_max_objective.opb"
  "PBCatcher/Tests/data/scan/max_multiline.pbp"

example := (scan_max_multiline_reflect : PBCatcher.OPBSpec.OPBMaxBounds _ (some 2) (some 2))

veripb_reflect_array scan_max_multiline_array
  "PBCatcher/Tests/data/v3/solution_logging_max_objective.opb"
  "PBCatcher/Tests/data/scan/max_multiline.pbp"

example := (scan_max_multiline_array :
  PBCatcher.Reflect.formulaBounds _ _ (-6) (some (-2)) (some (-2)))

-- UNSAT with objective constant 7 (`min: 1 x1 7`), conclusion over three lines:
-- the claim entry point with `.unsat`.
veripb_reflect scan_objconst_eobj7_reflect
  "PBCatcher/Tests/data/concl/objconst_off7.opb"
  "PBCatcher/Tests/data/scan/objconst_eobj7_multiline.pbp"

example := (scan_objconst_eobj7_reflect : PBCatcher.OPBSpec.OPBUnsat _)

veripb_reflect_array scan_objconst_eobj7_array
  "PBCatcher/Tests/data/concl/objconst_off7.opb"
  "PBCatcher/Tests/data/scan/objconst_eobj7_multiline.pbp"

example := (scan_objconst_eobj7_array : PBCatcher.Reflect.formulaUnsat _)

-- Output and conclusion on one line: no line starts with `conclusion`, so the
-- UNSAT entry point is not used (as in version 0.8.0); the scanned claim
-- `.unsat` goes to the claim entry point.
veripb_reflect scan_php21_oneline_reflect
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/scan/php21_oneline.pbp"

example := (scan_php21_oneline_reflect : PBCatcher.OPBSpec.OPBUnsat _)

veripb_reflect_array scan_php21_oneline_array
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/scan/php21_oneline.pbp"

example := (scan_php21_oneline_array : PBCatcher.Reflect.formulaUnsat _)

-- Wrong claims: the scanned claim is rejected, the fallback rejects too, with
-- the message of version 0.8.0.
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect scan_php21_sat_bad
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/scan/php21_sat_bad.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect scan_vc6_multiline_lb_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/scan/vc6_multiline_lb_bad.pbp"

/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect_array scan_vc6_multiline_lb_bad_array
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/scan/vc6_multiline_lb_bad.pbp"


-- `max:` objective with unequal bounds (VeriPB 3.0.2: `s VERIFIED BOUNDS -2 <=
-- obj <= 0`): VeriPB's bounds are on `-f`, so the statement is `0 ≤ max f ≤ 2`
-- (`OPBMaxBounds text (-ub) (-lb)`); a missing swap or negation changes it.
veripb_reflect scan_max_unequal_reflect
  "PBCatcher/Tests/data/v3/solution_logging_max_objective.opb"
  "PBCatcher/Tests/data/scan/max_unequal.pbp"

example := (scan_max_unequal_reflect : PBCatcher.OPBSpec.OPBMaxBounds _ (some 0) (some 2))

veripb_reflect_array scan_max_unequal_array
  "PBCatcher/Tests/data/v3/solution_logging_max_objective.opb"
  "PBCatcher/Tests/data/scan/max_unequal.pbp"

example := (scan_max_unequal_array :
  PBCatcher.Reflect.formulaBounds _ _ (-6) (some (-2)) (some 0))

-- Line breaks CR LF throughout, and tab indentation (with tabs between the
-- tokens of `output` and `conclusion`): the UNSAT entry point, as in 0.8.0.
veripb_reflect scan_php21_crlf_reflect
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/scan/php21_crlf.pbp"

example := (scan_php21_crlf_reflect : PBCatcher.OPBSpec.OPBUnsat _)

veripb_reflect_array scan_php21_crlf_array
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/scan/php21_crlf.pbp"

veripb_reflect scan_php21_tabs_reflect
  "PBCatcher/Tests/data/php21.opb"
  "PBCatcher/Tests/data/scan/php21_tabs.pbp"

example := (scan_php21_tabs_reflect : PBCatcher.OPBSpec.OPBUnsat _)

-- Known difference (a): a body line starts with the variable
-- `conclusionUNSAT` and the real conclusion does not start its line. Version
-- 0.8.0 took the body line for the conclusion and used the UNSAT entry point;
-- the scan uses the claim entry point with `.unsat`. Same statement.
veripb_reflect scan_cu_var_reflect
  "PBCatcher/Tests/data/scan/cu_var.opb"
  "PBCatcher/Tests/data/scan/cu_var.pbp"

example := (scan_cu_var_reflect : PBCatcher.OPBSpec.OPBUnsat _)

veripb_reflect_array scan_cu_var_array
  "PBCatcher/Tests/data/scan/cu_var.opb"
  "PBCatcher/Tests/data/scan/cu_var.pbp"

example := (scan_cu_var_array : PBCatcher.Reflect.formulaUnsat _)

-- Known difference (b): a line starts with a variable `outputx` or
-- `outputNONE`. The note is the one of the real `output` statement: none for
-- `output NONE` (0.8.0 printed `[output claim x ~yb zc not certified]` and
-- `[output claim x 1 yb >= 1 : ~ 1 not certified]`), and the note of
-- `output DERIVABLE FILE` (0.8.0 printed none, misled by `outputNONE`).
/--
info: Registered PBCatcher.Tests.Reflect.scan_outputx_sat_reflect : OPBSatisfiable (statement about the OPB text) (checked via reflection)
-/
#guard_msgs in
veripb_reflect scan_outputx_sat_reflect
  "PBCatcher/Tests/data/scan/outputx.opb"
  "PBCatcher/Tests/data/scan/outputx_sat.pbp"

/--
info: Registered PBCatcher.Tests.Reflect.scan_outputx_earlier_reflect : OPBSatisfiable (statement about the OPB text) (checked via reflection)
-/
#guard_msgs in
veripb_reflect scan_outputx_earlier_reflect
  "PBCatcher/Tests/data/scan/outputx.opb"
  "PBCatcher/Tests/data/scan/outputx_earlier.pbp"

/--
info: Registered PBCatcher.Tests.Reflect.scan_outputNONE_derivable_reflect : OPBSatisfiable (statement about the OPB text) [output claim DERIVABLE FILE not certified] (checked via reflection)
-/
#guard_msgs in
veripb_reflect scan_outputNONE_derivable_reflect
  "PBCatcher/Tests/data/scan/outputNONE.opb"
  "PBCatcher/Tests/data/scan/outputNONE_derivable.pbp"

-- A lower bound of 47 bytes, above `maxBoundTokenBytes`: no scanned claim,
-- the path of version 0.8.0 (claim from the checker) accepts it.
veripb_reflect scan_vc6_long_lb_reflect
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/scan/vc6_long_lb.pbp"

example := (scan_vc6_long_lb_reflect : PBCatcher.OPBSpec.OPBMinBounds _
  (some (-1000000000000000000000000000000000000000000000)) (some 3))

/-- The theorem `thm` is proved with the soundness theorem `yes` (its proof
term contains `yes` and not `no`). -/
private def provedWith (thm yes no : Lean.Name) : Lean.MetaM Bool := do
  let some (.thmInfo tv) := (← Lean.getEnv).find? thm
    | throwError "{thm} is not a theorem"
  let cs := tv.value.getUsedConstants
  return cs.contains yes && !cs.contains no

-- The entry point of each theorem: `Fast.checkOPBBoolFast_sound` (UNSAT entry
-- point) or `Fast.checkOPBClaimBoolFast_sound` (claim entry point) for
-- `veripb_reflect`, `checkProof_sound` or `checkProofClaim_sound` for
-- `veripb_reflect_array`.
#eval show Lean.MetaM Unit from do
  let u := ``PBCatcher.Reflect.Fast.checkOPBBoolFast_sound
  let c := ``PBCatcher.Reflect.Fast.checkOPBClaimBoolFast_sound
  let ua := ``PBCatcher.Reflect.checkProof_sound
  let ca := ``PBCatcher.Reflect.checkProofClaim_sound
  for (thm, yes, no) in [
      -- UNSAT, objective constant 0, conclusion at a line start
      (``php21_reflect, u, c), (``scan_php21_crlf_reflect, u, c),
      (``scan_php21_tabs_reflect, u, c), (``scan_php21_crlf_array, ua, ca),
      -- SAT, BOUNDS (min and max), UNSAT with objective constant 7
      (``sat3_hint_reflect, c, u), (``vc6_bounds_reflect, c, u),
      (``scan_max_unequal_reflect, c, u), (``scan_max_unequal_array, ca, ua),
      (``objconst_eobj7_reflect, c, u), (``scan_objconst_eobj7_array, ca, ua),
      -- UNSAT, conclusion not at a line start
      (``scan_php21_oneline_reflect, c, u), (``scan_php21_oneline_array, ca, ua),
      -- known difference (a): 0.8.0 used `u` and `ua` here
      (``scan_cu_var_reflect, c, u), (``scan_cu_var_array, ca, ua),
      -- bound token above the limit: the path of version 0.8.0
      (``scan_vc6_long_lb_reflect, c, u)] do
    unless ← provedWith thm yes no do
      throwError "{thm}: not proved with {yes}"


-- The array command on `conclusion UNSAT` at a line start with objective
-- constant 0, rejected: the fallback skips its UNSAT entry point (the same
-- term was just rejected) and the claim path rejects with the message of
-- version 0.8.0 (the text command: `vc6_fakeunsat_bad`).
/-- error: VeriPB reflection checker rejected the proof -/
#guard_msgs in
veripb_reflect_array vc6_fakeunsat_array_bad
  "PBCatcher/Tests/data/vc6.opb"
  "PBCatcher/Tests/data/vc6_fakeunsat_kernel.pbp"

end PBCatcher.Tests.Reflect
