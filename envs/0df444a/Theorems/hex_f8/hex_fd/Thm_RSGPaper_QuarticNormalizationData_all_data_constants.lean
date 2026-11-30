-- Prove2me | Theorems.hex_f8.hex_fd.Thm_RSGPaper_QuarticNormalizationData_all_data_constants
-- name    : RSGPaper.QuarticNormalizationData.all_data_constants
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:50:34.036625+00:00
-- url     : https://prove2.me/theorems/f8fd59ed-b0d4-580b-8df3-0b60161cdfdd
-- title:
--   Constant data maps from the translation differences
-- statement:
--   Under difference closure and the stated form of the data projection, the construction extracts constant data maps in the subspace from the function's translated differences.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNormalizationData.all_data_constants :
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
                    ∀ (z : RSGPaper.QuarticLiteralDirection.Data side),
                      (z, 0, 0) ∈ RSGPaper.QuarticNativeWitnessSpace.constants S := by sorry
