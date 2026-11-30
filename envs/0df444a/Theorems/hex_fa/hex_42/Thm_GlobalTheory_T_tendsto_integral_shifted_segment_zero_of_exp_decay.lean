-- Prove2me | Theorems.hex_fa.hex_42.Thm_GlobalTheory_T_tendsto_integral_shifted_segment_zero_of_exp_decay
-- name    : GlobalTheory.T.tendsto_integral_shifted_segment_zero_of_exp_decay
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:36:57.066877+00:00
-- url     : https://prove2.me/theorems/fa422a4c-b6ae-4ab1-a621-d83a6e638a83
-- title:
--   T: tendsto integral shifted segment zero of exp decay
-- statement:
--   The T construction uses the tendsto integral shifted segment zero of exp decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TopSideIntegralTendstoZeroStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TopSideIntegralTendstoZeroStatement.lean#L5-L8

import Mathlib
import Definitions.hex_cb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TopSideIntegralTendstoZero
import Definitions.hex_a7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TopSideIntegralTendstoZeroStatement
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

theorem GlobalTheory.T.tendsto_integral_shifted_segment_zero_of_exp_decay : ∀ (g : ℂ → ℂ) (K c : ℝ) (m : ℕ) (τ : ℂ), ContinuousOn g {z : ℂ | 0 < z.im} → 0 < c →
    (∀ z : ℂ, 1 ≤ z.im → ‖g z‖ ≤ K * Real.exp (-c * z.im) * (1 + ‖z‖) ^ m) → 1 ≤ τ.im →
    Tendsto (fun S : ℝ => ∫ t in (0:ℝ)..1, g (Complex.I + t * (τ - Complex.I) + S * Complex.I)) atTop (𝓝 0) := by sorry
