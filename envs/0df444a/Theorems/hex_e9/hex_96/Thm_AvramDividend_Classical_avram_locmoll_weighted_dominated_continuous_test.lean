-- Prove2me | Theorems.hex_e9.hex_96.Thm_AvramDividend_Classical_avram_locmoll_weighted_dominated_continuous_test
-- name    : AvramDividend.Classical.avram_locmoll_weighted_dominated_continuous_test
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:30:02.048615+00:00
-- url     : https://prove2.me/theorems/e996e1c9-d587-57b0-aa5c-464d46c517f0
-- title:
--   Weighted exponential test convergence under an integrable continuous dominating test with convergent total mass
-- statement:
--   The quadratic-weighted small-time limit extends to continuous tests on the positive half-line dominated by a continuous envelope bounded away from zero, provided the envelope integrals converge to their Gaussian and jump limit. Continuous cutoffs near zero and dominated convergence control the approximation error.
-- source:
--   Supporting theorem for 236ff61f-7bbe-42c7-a6d3-5936810eac48, extending d436a395-9517-502b-a57f-0a5ab25730c8.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_weighted_dominated_continuous_test
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (H G : ℝ → ℝ) (hH : ContinuousOn H (Ioi 0))
    (hG : ContinuousOn G (Ioi 0))
    (hdom : ∀ u > 0, |H u| ≤ G u)
    (hbounded : ∀ a > 0, ∃ M : ℝ, ∀ u ≥ a, G u ≤ M)
    (hsource : ∀ h : ℝ, Integrable (fun ω =>
      (Real.exp (X.X h.toNNReal ω)-1)^2 * G (Real.exp (X.X h.toNNReal ω))) P)
    (hjump : IntegrableOn (fun z => (Real.exp z-1)^2 * G (Real.exp z)) (Iio 0) X.ν)
    (hlimit : Tendsto (fun h : ℝ => (∫ ω, (Real.exp (X.X h.toNNReal ω)-1)^2 *
      G (Real.exp (X.X h.toNNReal ω)) ∂P) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2 * G 1 +
        ∫ z in Iio (0 : ℝ), (Real.exp z-1)^2 * G (Real.exp z) ∂X.ν))) :
    Tendsto (fun h : ℝ => (∫ ω, (Real.exp (X.X h.toNNReal ω)-1)^2 *
      H (Real.exp (X.X h.toNNReal ω)) ∂P) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2 * H 1 +
        ∫ z in Iio (0 : ℝ), (Real.exp z-1)^2 * H (Real.exp z) ∂X.ν)) := by sorry
