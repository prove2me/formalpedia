-- Prove2me | Theorems.hex_e7.hex_cc.Thm_GlobalTheory_CompanionTheory_HoloFamily_differentiableOn_integral_mul_cexp
-- name    : GlobalTheory.CompanionTheory.HoloFamily.differentiableOn_integral_mul_cexp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:00:05.580602+00:00
-- url     : https://prove2.me/theorems/e7cc01de-52f5-500a-b41a-b947506cb70d
-- title:
--   Holo Family: differentiable On integral mul cexp
-- statement:
--   The Holo Family construction uses the differentiable On integral mul cexp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalf.lean#L55-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalf.lean#L55-L108

import Mathlib
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HoloFamily

theorem GlobalTheory.CompanionTheory.HoloFamily.differentiableOn_integral_mul_cexp
    {X : Type} [MeasurableSpace X] (μ : Measure X) (G : X → ℂ) (L : X → ℝ)
    (hG : AEStronglyMeasurable G μ) (hL : Measurable L)
    (hI : ∀ σ : ℝ, 0 < σ → Integrable (fun x => ‖G x‖ * Real.exp (σ * L x)) μ) :
    DifferentiableOn ℂ (fun u : ℂ => ∫ x, G x * Complex.exp (u * (L x : ℂ)) ∂μ)
      {u : ℂ | 0 < u.re} := by sorry
