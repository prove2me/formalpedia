-- Prove2me | Theorems.hex_fe.hex_61.Thm_Kyprianou_Ch06_geometricKillingSurvivalTail
-- name    : Kyprianou.Ch06.geometricKillingSurvivalTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:45:33.778641+00:00
-- url     : https://prove2.me/theorems/fe61c33f-186f-522a-9118-6e7de2c26e18
-- title:
--   Geometric killing count: survival tail, including infinite count
-- statement:
--   If a WithTop Nat-valued geometric killing count has finite masses (1-rho)rho^n, its survival probability at count n equals rho^n, including rho=1.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem geometricKillingSurvivalTail {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rho : ℝ) (hr : 0 ≤ rho ∧ rho ≤ 1)
    (N : Ω → WithTop ℕ) (hN : Measurable N)
    (hMass : ∀ n : ℕ, P {w | N w = (n : WithTop ℕ)} =
      ENNReal.ofReal ((1-rho)*rho^n)) :
    ∀ n : ℕ, P {w | (n : WithTop ℕ) ≤ N w} = ENNReal.ofReal (rho^n) := by
  sorry

end Kyprianou.Ch06
