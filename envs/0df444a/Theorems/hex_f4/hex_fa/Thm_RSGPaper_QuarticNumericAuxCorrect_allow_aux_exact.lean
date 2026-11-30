-- Prove2me | Theorems.hex_f4.hex_fa.Thm_RSGPaper_QuarticNumericAuxCorrect_allow_aux_exact
-- name    : RSGPaper.QuarticNumericAuxCorrect.allow_aux_exact
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:23:18.708168+00:00
-- url     : https://prove2.me/theorems/f4fa0886-1f8f-581b-85e2-133ed2156773
-- title:
--   Correctness of the auxiliary admissibility test
-- statement:
--   When the numeric configuration has the specified storage bounds, its Boolean auxiliary acceptance test succeeds exactly when the typed auxiliary annihilation condition holds.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericAuxCorrect.allow_aux_exact :
∀ (x : RSGPaper.QuarticNumericDirections.Config),
  2 ^ RSGPaper.QuarticChannelLayout.dataWidth x.2.1 ≤ List.length x.1 →
    RSGPaper.QuarticNumericNativeCorrect.Room x →
      2 ^ (x.2.1 + 1) ≤ List.length x.1 →
        ∀ (u l : RSGPaper.QuarticLiteralDirection.Data x.2.1),
          RSGPaper.QuarticNumericCouplers.allowAux (x, RSGPaper.QuarticNumericModel.prepared (x.1, x.2.1))
                (RSGPaper.ChartNumericInput.vectorCode u) (RSGPaper.ChartNumericInput.vectorCode l) =
              Bool.true ↔
            RSGPaper.QuarticAuxJoint.Ann u (RSGPaper.CubicGauge.dotLinear l) := by sorry
