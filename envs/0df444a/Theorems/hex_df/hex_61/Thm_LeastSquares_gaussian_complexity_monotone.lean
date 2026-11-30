-- Prove2me | Theorems.hex_df.hex_61.Thm_LeastSquares_gaussian_complexity_monotone
-- name    : LeastSquares.gaussian_complexity_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:12.266785+00:00
-- url     : https://prove2.me/theorems/df616fd8-0570-50ea-acca-0e5ec472e3eb
-- title:
--   Least Squares: gaussian complexity monotone
-- statement:
--   Gaussian complexity monotonicity.
--
--   For star-shaped H and 0 < δ ≤ t:
--     G_n(t; H) / t ≤ G_n(δ; H) / δ
--
--   This says the function δ ↦ G_n(δ)/δ is non-increasing.
--
--   The proof uses:
--   1. scaled_biSup_le to show pointwise (δ/t) * sup_h |...| ≤ sup_g |...|
--   2. Integration preserves this inequality
--   3. Linearity of integration with scalars
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L340-L386
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L340-L386

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.gaussian_complexity_monotone {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {x : Fin n → X} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t)
    -- Integrability hypotheses (required for measure-theoretic argument)
    (hint_t : Integrable (fun w => ⨆ h ∈ localizedBall H t x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall H δ x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    -- Boundedness hypothesis (for supremum to be well-defined)
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall H t x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    LocalGaussianComplexity n H t x / t ≤ LocalGaussianComplexity n H δ x / δ := by sorry
