-- Prove2me | Theorems.hex_e0.hex_24.Thm_GaussianPoincare_tendsto_n_sq_diff_sub_four_deriv_sq
-- name    : GaussianPoincare.tendsto_n_sq_diff_sub_four_deriv_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:41.55677+00:00
-- url     : https://prove2.me/theorems/e02418ba-23cb-5d19-a91d-b4bfd93f723b
-- title:
--   Gaussian Poincare: tendsto n sq diff sub four deriv sq
-- statement:
--   **Key Intermediate Result**: The difference between n * E[(f(a⁺)-f(a⁻))²] and 4*E[(f'(Sₙ))²]
--   tends to zero as n → ∞.
--
--   This follows from the MVT: f(a⁺) - f(a⁻) = f'(ξ) * (2/√n) where |ξ - Sₙ| ≤ 2/√n,
--   and the Lipschitz continuity of f'.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L749-L832
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L749-L832

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound

theorem GaussianPoincare.tendsto_n_sq_diff_sub_four_deriv_sq {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n : ℕ => (↑(n + 1) : ℝ) *
        ∫ x, (f (aPlusProd (n + 1) 0 x) - f (aMinusProd (n + 1) 0 x))^2
          ∂rademacherProductMeasure (n + 1) -
      4 * ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1))
    atTop (𝓝 0) := by sorry
