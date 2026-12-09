-- Prove2me | Theorems.hex_e9.hex_ad.Thm_Noba2021_Bridges_averageRetainsStoppedHarmonic
-- name    : Noba2021.Bridges.averageRetainsStoppedHarmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:31:11.634479+00:00
-- url     : https://prove2.me/theorems/e9ad2f25-faec-5650-be01-44824ec3ffec
-- title:
--   Shift averaging preserves a shared stopped harmonic identity
-- statement:
--   The stopped value equality holds on the shift support and product integrability follows from the actual Lipschitz payoff and integrable stopped displacement.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.averageRetainsStoppedHarmonic {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun s : ℝ => s) μ)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (Z b : Ω → ℝ) (hZ : Measurable Z) (hZI : Integrable Z P) (hb : Measurable b)
    (hb₀ : ∀ ω, 0 ≤ b ω) (hb₁ : ∀ ω, b ω ≤ 1) (x : ℝ)
    (h : ∀ᵐ s ∂μ, w (x+s) = ∫ ω, b ω*w (x+s+Z ω) ∂P) :
    let A (y : ℝ) := ∫ s, w (y+s) ∂μ
    Integrable (fun ω => b ω*A (x+Z ω)) P ∧ A x = ∫ ω, b ω*A (x+Z ω) ∂P := by sorry
