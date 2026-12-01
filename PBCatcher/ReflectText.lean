/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.OPBRefine
import PBCatcher.StepRefine

/-!
# Soundness of the checker entry points on the OPB text

`veripb_reflect` (`PBCatcher/ReflectCmd.lean`) evaluates
`Fast.checkOPBBoolFast opb proof` or `Fast.checkOPBClaimBoolFast opb proof c`
(`PBCatcher/Reflect.lean`, compiled into the precompiled library) natively and
applies the theorems of this module to the evaluation axiom. Each theorem
composes three proved steps:

* the fast checker equals the verified one (`StepRefine.checkProofBoolFast_eq`,
  `StepRefine.checkProofClaimBoolFast_eq`) and the verified one is sound
  (`checkProof_sound`, `checkProofClaim_sound`), through
  `StepRefine.checkProofBoolFast_sound` and `checkProofClaimBoolFast_sound`;
* the parser computes the instance of the specification
  (`OPBRefine.parseOPBNamed_toOption`);
* the checker's statement about the instance is the statement of
  `PBCatcher/OPBSpecCore.lean` about the text (`OPBRefine.parseOPBNamed_unsat`,
  `parseOPBNamed_sat`, `parseOPBNamed_minBounds`, `parseOPBNamed_maxBounds`).

This module is not precompiled: it imports the refinement proofs, which belong
to the library `PBCatcher`.
-/

namespace PBCatcher.Reflect

open PBCatcher.OPBSpec PBCatcher.OPBRefine

/-- The meaning of a text claim: a predicate of `PBCatcher/OPBSpecCore.lean`. -/
def TextClaim.meaning (s : String) : TextClaim → Prop
  | .unsat => OPBUnsat s
  | .sat => OPBSatisfiable s
  | .minBounds lb ub => OPBMinBounds s lb ub
  | .maxBounds lb ub => OPBMaxBounds s lb ub

/-- **Soundness of the UNSAT entry point on the texts.** -/
theorem Fast.checkOPBBoolFast_sound (opb proof : String)
    (h : Fast.checkOPBBoolFast opb proof = true) : OPBUnsat opb := by
  unfold Fast.checkOPBBoolFast at h
  split at h
  · rename_i I hI
    exact parseOPBNamed_unsat hI (Fast.StepRefine.checkProofBoolFast_sound _ _ _ _ _ h)
  · simp at h

/-- **Soundness of the claim entry point on the texts.** -/
theorem Fast.checkOPBClaimBoolFast_sound (opb proof : String) (c : TextClaim)
    (h : Fast.checkOPBClaimBoolFast opb proof c = true) : c.meaning opb := by
  unfold Fast.checkOPBClaimBoolFast at h
  split at h
  · rename_i I hI
    split at h
    · rename_i k hk
      have hc := Fast.StepRefine.checkProofClaimBoolFast_sound _ _ _ _ _ _ _ h
      cases c with
      | unsat =>
        simp only [TextClaim.toClaim, Option.some.injEq] at hk
        subst hk
        exact parseOPBNamed_unsat hI hc
      | sat =>
        simp only [TextClaim.toClaim, Option.some.injEq] at hk
        subst hk
        exact parseOPBNamed_sat hI hc
      | minBounds lb ub =>
        simp only [TextClaim.toClaim] at hk
        split at hk
        · rename_i o ho
          cases hm : o.fromMax
          · simp only [hm, Bool.false_eq_true, ite_false, Option.some.injEq] at hk
            subst hk
            exact parseOPBNamed_minBounds hI ho hm hc
          · simp [hm] at hk
        · simp at hk
      | maxBounds lb ub =>
        simp only [TextClaim.toClaim] at hk
        split at hk
        · rename_i o ho
          cases hm : o.fromMax
          · simp [hm] at hk
          · simp only [hm, ite_true, Option.some.injEq] at hk
            subst hk
            exact parseOPBNamed_maxBounds hI ho hm hc
        · simp at hk
    · simp at h
  · simp at h

end PBCatcher.Reflect
