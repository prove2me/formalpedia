-- Prove2me | Theorems.hex_ef.hex_50.Thm_RSGPaper_QuarticClauseAdjustment_adjusts_clause
-- name    : RSGPaper.QuarticClauseAdjustment.adjusts_clause
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:30.575138+00:00
-- url     : https://prove2.me/theorems/ef502358-b571-584b-9611-5a63ef00ee0f
-- title:
--   Adjusting a profile at an unsatisfied clause
-- statement:
--   If a literal offset belongs to the contracted data-derivative span, a local witness profile adjusts the normalized profile to fix the root and the affected endpoint. The first quadratic component of its derivative at that edge remains the specified polar map.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticClauseAdjustment.adjusts_clause :
∀ {side : ℕ}
  (S :
    Submodule RSGPaper.BooleanMonomials.Bit
      (RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side)),
  RSGPaper.QuarticNormalizationData.DifferenceClosed S →
    ∀ (f : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
      (∀ (a : RSGPaper.QuarticLiteralDirection.Position side), RSGPaper.QuarticJointGuards.delta a f ∈ S) →
        ∀ (p : RSGPaper.BooleanMonomials.Coefficients (RSGPaper.QuarticChannelLayout.dataWidth side))
          (L :
            RSGPaper.QuarticLiteralDirection.Position side →ₗ[RSGPaper.BooleanMonomials.Bit]
              RSGPaper.QuarticLiteralDirection.Position side),
          RSGPaper.QuarticNormalizationData.Shape f p L →
            RSGPaper.QuarticDataTensor.HomogeneousBound p →
              ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
                RSGPaper.QuarticSliceRead.QuarticEntries p weight →
                  0 < side →
                    f 0 = 0 →
                      (∀ (x : RSGPaper.QuarticLiteralDirection.Position side),
                          (f x).2.2 ∈ RSGPaper.QuarticSecondSupport.allowed side) →
                        ∀ (u : RSGPaper.QuarticLiteralDirection.Data side),
                          RSGPaper.QuarticClauseOffset.offset p u ∈ RSGPaper.QuarticCoreHyperplane.contracted p u →
                            (f (RSGPaper.QuarticLiteralDirection.a u)).2.2 =
                                (RSGPaper.QuarticSecondCorrection.nativePolar
                                    (RSGPaper.QuarticChannelLayout.dataWidth side)
                                    (RSGPaper.QuarticLiteralDirection.a u))
                                  (RSGPaper.QuarticLiteralDirection.b u) →
                              ∃ h ∈ S,
                                (f + h) 0 = 0 ∧
                                  (f + h) (RSGPaper.QuarticLiteralDirection.a u) = 0 ∧
                                    ∀ (x : RSGPaper.QuarticLiteralDirection.Position side),
                                      (RSGPaper.QuarticJointGuards.delta (RSGPaper.QuarticLiteralDirection.a u) (f + h)
                                              x).2.1 =
                                        RSGPaper.QuarticFirstPolar.polar (RSGPaper.QuarticLiteralDirection.a u) x := by sorry
