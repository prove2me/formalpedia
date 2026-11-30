-- Prove2me | Theorems.hex_e8.hex_b5.Thm_Kyprianou_Ch06_poissonSurvivalWeightIdentity
-- name    : Kyprianou.Ch06.poissonSurvivalWeightIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:53:08.118836+00:00
-- url     : https://prove2.me/theorems/e8b5b9fc-fb27-5a73-97c5-d6fb4159e857
-- title:
--   Poisson thinning survival weight
-- statement:
--   Multiplying the rate-lambda-rho Poisson probability of n events by the independent rate-lambda-(1-rho) survival probability gives the rate-lambda Poisson probability times rho to the nth power. The exponential factors combine and the powers factor. This identity applies to every interval, including zero duration and rho=1; multiplying over ordered intervals gives the alive count-prefix weights for Exercise 6.3.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.Probability.Distributions.Poisson.Basic
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem poissonSurvivalWeightIdentity (rho lambda t : ℝ) (hrho : 0 < rho ∧ rho ≤ 1)
    (hlambda : 0 < lambda) (ht : 0 ≤ t) (n : ℕ) :
    poissonMeasure (ENNReal.ofReal (lambda * rho * t)).toNNReal {n} *
      ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * t)) =
    poissonMeasure (ENNReal.ofReal (lambda * t)).toNNReal {n} *
      ENNReal.ofReal (rho ^ n) := by
  sorry
end Kyprianou.Ch06
