-- Prove2me | Theorems.hex_ec.hex_40.Thm_Noba2021_Bridges_uniformStepFromSmallCutoff
-- name    : Noba2021.Bridges.uniformStepFromSmallCutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:19:11.04522+00:00
-- url     : https://prove2.me/theorems/ec40237d-f1cc-5ece-a802-243ec336d392
-- title:
--   Uniform small-time generator convergence from jump cutoffs
-- statement:
--   Choose a cutoff with arbitrarily small quadratic energy, then send the time step to zero using the explicit square-root remainder bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.uniformStepFromSmallCutoff (R : ℝ → ℝ → ℝ) (energy : ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hE : Tendsto energy (𝓝[>] (0:ℝ)) (𝓝 0))
    (h : ∀ η, 0 < η → η ≤ 1 → ∃ K : ℝ, 0 ≤ K ∧
      ∀ t, 0 < t → t ≤ 1 → ∀ x, |R t x| ≤ t*(C*energy η+K*Real.sqrt t)) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → ∀ x, |R t x| ≤ t*ε := by sorry
