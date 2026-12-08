-- Prove2me | Theorems.hex_ec.hex_7b.Thm_Noba2018_Periodic_Bridges_discounted_independent_arrival_density
-- name    : Noba2018.Periodic.Bridges.discounted_independent_arrival_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:06:01.80282+00:00
-- url     : https://prove2.me/theorems/ec7b8465-1c06-560b-8327-33e18b29bffb
-- title:
--   Integrating an independent exponential arrival adds its rate to the discount
-- statement:
--   An arbitrary nonnegative measurable test of independent exponential wait and path has the discounted exponential-density integral with discount q plus r.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discounted_independent_arrival_density {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ≥0 × Ω → ℝ≥0∞) (hF : Measurable F) (q r : ℝ) (hr : 0 < r) :
    (∫⁻ z : Ω × ℝ, ENNReal.ofReal (Real.exp (-q*z.2)) * F (z.2.toNNReal,z.1)
      ∂(P.prod (expMeasure r))) =
      ENNReal.ofReal r * (∫⁻ t : ℝ≥0,
        ENNReal.ofReal (Real.exp (-(q+r)*(t : ℝ))) * ∫⁻ w, F (t,w) ∂P
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ))))) := by sorry
