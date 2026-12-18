-- Prove2me | Theorems.hex_fb.hex_59.Thm_GlobalTheory_T_cone_ball_log_gap_integral
-- name    : GlobalTheory.T.cone_ball_log_gap_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T03:27:09.211861+00:00
-- url     : https://prove2.me/theorems/fb5922a5-e618-5611-9fa1-7470abc49b98
-- title:
--   T: cone ball log gap integral
-- statement:
--   The T construction uses the cone ball log gap integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ConeBallLogGapIntegralStatement.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ConeBallLogGapIntegralStatement.lean#L9-L16

import Mathlib
import Definitions.hex_c9.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConeBallLogGapIntegral
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_ed.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConeBallLogGapIntegralStatement
import Theorems.hex_5b.hex_0e.Thm_GlobalTheory_CompanionTheory_Relay_cone_ball_log_gap_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cone_ball_log_gap_integral : ∀ (n e : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
  (f : MvPolynomial (Fin (e + 1) × Fin n) ℂ) (u : Fin n → ℂ),
  IsProjPrime W → IsChowForm W (e + 1) f → linForm u ∉ W →
    ∫⁻ y in coneBall h W, logGap h u y ∂(Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) < ⊤ ∧
      (∫⁻ y in coneBall h W, logGap h u y ∂(Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ))).toReal =
        Real.log (h.norm u) * ((Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) (coneBall h W)).toReal -
          ∫ y in coneBall h W, fsLog h u (h.pointOf y) ∂(Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) := by sorry
