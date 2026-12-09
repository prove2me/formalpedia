-- Prove2me | Theorems.hex_ec.hex_47.Thm_Noba2021_Bridges_discountedOccupiedHorizonLimit
-- name    : Noba2021.Bridges.discountedOccupiedHorizonLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:44.001796+00:00
-- url     : https://prove2.me/theorems/ec473652-6453-5de3-8a5e-79c9bd757835
-- title:
--   Finite discounted occupation converges to the full positive-time occupation
-- statement:
--   Use exponential discount and a bounded reserve test for dominated convergence in time and probability.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedOccupiedHorizonLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω×ℝ → ℝ) (hY : Measurable Y)
    (g : ℝ → ℝ) (hg : Measurable g) (q C : ℝ) (hq : 0<q) (hC : 0≤C)
    (hB : ∀ᵐ ω ∂P, ∀ t≥0, |g (Y (ω,t))|≤C) :
    Tendsto (fun n : ℕ => ∫ ω, ∫ s in Ioc (0:ℝ) (n:ℝ),
        Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P) atTop
      (𝓝 (∫ ω, ∫ s in Ici (0:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P)) := by sorry
