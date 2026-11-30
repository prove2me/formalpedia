-- Prove2me | Theorems.hex_f5.hex_1d.Thm_GlobalTheory_T_differentiableOn_laplace_integral_right_half
-- name    : GlobalTheory.T.differentiableOn_laplace_integral_right_half
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:19:50.757181+00:00
-- url     : https://prove2.me/theorems/f51d210c-b2b5-5605-be2e-2d8083ba2a59
-- title:
--   T: differentiable On laplace integral right half
-- statement:
--   The T construction uses the differentiable On laplace integral right half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalfStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalfStatement.lean#L6-L7

import Mathlib
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalf
import Mathlib
import Definitions.hex_eb.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.differentiableOn_laplace_integral_right_half : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (G : X → ℂ) (L : X → ℝ), AEStronglyMeasurable G μ → Measurable L → (∀ σ : ℝ, 0 < σ → Integrable (fun x => ‖G x‖ * Real.exp (σ * L x)) μ) → DifferentiableOn ℂ (fun u : ℂ => ∫ x, G x * Complex.exp (u * (L x : ℂ)) ∂μ) {u : ℂ | 0 < u.re} := by sorry
