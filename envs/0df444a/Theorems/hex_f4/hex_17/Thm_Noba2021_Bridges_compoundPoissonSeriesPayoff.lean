-- Prove2me | Theorems.hex_f4.hex_17.Thm_Noba2021_Bridges_compoundPoissonSeriesPayoff
-- name    : Noba2021.Bridges.compoundPoissonSeriesPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:23:53.843036+00:00
-- url     : https://prove2.me/theorems/f417051b-0366-50ae-8802-700cb897537c
-- title:
--   Uniform first-order increment for Lipschitz payoffs under compound Poisson law
-- statement:
--   Convolution moments bound the payoff change by the jump count. The Poisson first-order remainder gives the uniform second-order bound in its parameter.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_ce.hex_9c.Thm_Noba2021_Bridges_compoundPoissonProbabilitySeries
import Theorems.hex_b3.hex_43.Thm_Noba2021_Bridges_markConvolutionAbsoluteMoment
import Theorems.hex_25.hex_55.Thm_Noba2021_Bridges_poissonCountFirstMoment
import Theorems.hex_ac.hex_28.Thm_Noba2021_Bridges_poissonFirstOrderPayoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.compoundPoissonSeriesPayoff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) (r : ℝ≥0)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (x : ℝ) :
    let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
    let N (n : ℕ) := ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) • W n
    let J := Measure.sum N
    Integrable (fun z => w (x+z)) J ∧
    |(∫ z, w (x+z) ∂J)-w x-(r:ℝ)*(∫ z, w (x+z)-w x ∂μ)| ≤
      2*((L:ℝ)*(∫ z, |z| ∂μ))*(r:ℝ)^2 := by sorry
