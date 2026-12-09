-- Prove2me | Theorems.hex_df.hex_d5.Thm_Noba2021_Bridges_finiteNegativeJumpTimeLaplaceLaw
-- name    : Noba2021.Bridges.finiteNegativeJumpTimeLaplaceLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:01.086279+00:00
-- url     : https://prove2.me/theorems/dfd5aaed-4377-5e9a-b592-580a80993363
-- title:
--   Finite negative jump law with characteristic and Laplace exponents
-- statement:
--   Derive both exact transforms for the same finite negative jump law, including a zero-rate atom.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_ce.hex_9c.Thm_Noba2021_Bridges_compoundPoissonProbabilitySeries
import Theorems.hex_11.hex_9a.Thm_Noba2021_Bridges_compoundPoissonSeriesExponentialMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteNegativeJumpTimeLaplaceLaw (ν : Measure ℝ) [IsFiniteMeasure ν] (hneg : ν (Ioi 0)=0) (t : ℝ≥0) :
    ∃ J : Measure ℝ, IsProbabilityMeasure J ∧
      (∀ ξ : ℝ, charFun J ξ =
        Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂ν))) ∧
      (∀ θ≥(0:ℝ), (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂J) =
        ENNReal.ofReal (Real.exp ((t:ℝ)*(∫ z, Real.exp (θ*z)-1 ∂ν)))) := by sorry
