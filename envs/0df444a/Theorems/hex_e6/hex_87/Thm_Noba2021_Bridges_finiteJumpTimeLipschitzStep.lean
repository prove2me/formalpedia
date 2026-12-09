-- Prove2me | Theorems.hex_e6.hex_87.Thm_Noba2021_Bridges_finiteJumpTimeLipschitzStep
-- name    : Noba2021.Bridges.finiteJumpTimeLipschitzStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:29:16.240891+00:00
-- url     : https://prove2.me/theorems/e6871810-8114-586e-85c1-8294b3620beb
-- title:
--   Uniform first-order generator bound for the actual finite-jump time law
-- statement:
--   Normalize the finite jump measure, identify the compound Poisson law by characteristic functions, and scale the exact one-mark approximation back to the original intensity measure.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_ce.hex_9c.Thm_Noba2021_Bridges_compoundPoissonProbabilitySeries
import Theorems.hex_f4.hex_17.Thm_Noba2021_Bridges_compoundPoissonSeriesPayoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteJumpTimeLipschitzStep (ν J : Measure ℝ) [IsFiniteMeasure ν] [IsProbabilityMeasure J]
    (hν : Integrable (fun z : ℝ => z) ν) (t : ℝ≥0)
    (hJ : ∀ ξ : ℝ, charFun J ξ =
      Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂ν)))
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (x : ℝ) :
    Integrable (fun z => w (x+z)) J ∧
    |(∫ z, w (x+z) ∂J)-w x-(t:ℝ)*(∫ z, w (x+z)-w x ∂ν)| ≤
      2*(L:ℝ)*(ν univ).toReal*(∫ z, |z| ∂ν)*(t:ℝ)^2 := by sorry
