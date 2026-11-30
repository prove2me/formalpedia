-- Prove2me | Theorems.hex_e4.hex_4f.Thm_ActuarialValuation_exSurvival_derivative
-- name    : ActuarialValuation.exSurvival_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:05:09.948935+00:00
-- url     : https://prove2.me/theorems/e44f3672-246c-475f-bb25-ffdc364f8582
-- title:
--   Positive-shape generalized Pareto survival and severity density: exSurvival_derivative
-- statement:
--   The GPD density is minus the actual survival derivative. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   S(x)=\left(1+\frac{\xi x}{\sigma}\right)^{-1/\xi}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. NIST, Conditional Mean Exceedance: generalized Pareto distribution, https://itl.nist.gov/div898/software/dataplot/refman1/auxillar/cme.htm; NIST, Extreme Value Type I Distribution, https://www.itl.nist.gov/div898/handbook/eda/section3/eda366g.htm; Annual Review of Statistics, Extreme Value Analysis for Financial Risk Management, https://doi.org/10.1146/annurev-statistics-042720-015705. Parent topic: Generalized Pareto survival and quantiles, threshold excess stability, expected shortfall, Gumbel and positive-shape GEV loss maxima. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://itl.nist.gov/div898/software/dataplot/refman1/auxillar/cme.htm

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_29.hex_ff.Def_actuarial_exSurvival
import Definitions.hex_c2.hex_9e.Def_actuarial_exDensity

namespace ActuarialValuation

theorem exSurvival_derivative (xi sigma x : ℝ) (hxi : 0<xi) (hs : 0<sigma) (hx : 0≤x) : HasDerivAt (fun t => exSurvival xi sigma t) (-exDensity xi sigma x) x := by sorry

end ActuarialValuation
