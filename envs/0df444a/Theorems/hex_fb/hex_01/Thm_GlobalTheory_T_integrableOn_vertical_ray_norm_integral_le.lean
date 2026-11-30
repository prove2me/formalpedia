-- Prove2me | Theorems.hex_fb.hex_01.Thm_GlobalTheory_T_integrableOn_vertical_ray_norm_integral_le
-- name    : GlobalTheory.T.integrableOn_vertical_ray_norm_integral_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:28:16.349317+00:00
-- url     : https://prove2.me/theorems/fb011d39-daab-5246-8a24-d33c3ff54791
-- title:
--   T: integrable On vertical ray norm integral le
-- statement:
--   The T construction uses the integrable On vertical ray norm integral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnVerticalRayNormIntegralLeStatement.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnVerticalRayNormIntegralLeStatement.lean#L5-L10

import Mathlib
import Definitions.hex_cf.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnVerticalRayNormIntegralLe
import Definitions.hex_16.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnVerticalRayNormIntegralLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrableOn_vertical_ray_norm_integral_le : ∀ (g : ℂ → ℂ) (K c : ℝ) (m : ℕ) (τ : ℂ), ContinuousOn g {z : ℂ | 0 < z.im} → 0 < c →
    (∀ z : ℂ, 1 ≤ z.im → ‖g z‖ ≤ K * Real.exp (-c * z.im) * (1 + ‖z‖) ^ m) → 1 ≤ τ.im →
    IntegrableOn (fun s : ℝ => g (τ + s * Complex.I)) (Ioi 0) ∧
      ‖∫ s in Ioi (0:ℝ), g (τ + s * Complex.I)‖ ≤
        K * Real.exp (-c * τ.im) * (1 + ‖τ‖) ^ m * ∫ s in Ioi (0:ℝ), Real.exp (-c * s) * (1 + s) ^ m := by sorry
