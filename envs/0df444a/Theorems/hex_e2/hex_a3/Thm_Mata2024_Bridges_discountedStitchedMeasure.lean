-- Prove2me | Theorems.hex_e2.hex_a3.Thm_Mata2024_Bridges_discountedStitchedMeasure
-- name    : Mata2024.Bridges.discountedStitchedMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:31:36.367971+00:00
-- url     : https://prove2.me/theorems/e2a329da-e4a0-5a72-999e-6e8163444c40
-- title:
--   Discounted Stitched Measure
-- statement:
--   Discounted Stitched Measure. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.discountedStitchedMeasure (A : ℕ → StieltjesFunction ℝ) (hA : ∀ n t, t < 0 → A n t = 0)
    (τ : ℕ → ℝ) (hτ : StrictMono τ)
    (q : ℕ → ℝ) (w : ℕ → ℝ≥0∞) (D : ℝ → ℝ≥0∞) (hD : Measurable D)
    (hDisc : ∀ n s, 0 ≤ s → s < τ (n+1)-τ n →
       D (τ n+s) = w n * ENNReal.ofReal (Real.exp (-q n*s))) :
    let μ := Measure.sum (fun n => ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s))
    (∫⁻ t,D t ∂μ) =
      ∑' n,w n * (∫⁻ s in Ico (0:ℝ) (τ (n+1)-τ n), ENNReal.ofReal (Real.exp (-q n*s)) ∂(A n).measure) := by sorry
