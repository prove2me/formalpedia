-- Prove2me | Theorems.hex_fa.hex_ed.Thm_Noba2021_Bridges_centeredScaledGeneratorLimit
-- name    : Noba2021.Bridges.centeredScaledGeneratorLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:33:06.155845+00:00
-- url     : https://prove2.me/theorems/faedeb7a-6f26-51b8-b97d-5ada514bab6f
-- title:
--   Quadratic generator limit of a centered square-integrable scaled increment
-- statement:
--   The centered term cancels, then dominated convergence gives the quadratic generator contribution.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.centeredScaledGeneratorLimit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (x d e C : ℝ) (hf : Measurable f) (hC : 0 ≤ C)
    (hI : Integrable (fun y : ℝ => y) μ) (hM : ∫ y, y ∂μ = 0)
    (hQ : Integrable (fun y : ℝ => y^2) μ)
    (hTaylor : ∀ y, |f (x+y)-f x-d*y| ≤ C*y^2)
    (hlim : Tendsto (fun u : ℝ => (f (x+u)-f x-d*u)/u^2) (𝓝[≠]0) (𝓝 e)) :
    Tendsto (fun t : ℝ => ((∫ y, f (x+Real.sqrt t*y) ∂μ)-f x)/t)
      (𝓝[>]0) (𝓝 (e*(∫ y, y^2 ∂μ))) := by sorry
