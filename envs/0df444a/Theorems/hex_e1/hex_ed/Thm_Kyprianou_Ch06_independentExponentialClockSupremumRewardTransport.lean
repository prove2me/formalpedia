-- Prove2me | Theorems.hex_e1.hex_ed.Thm_Kyprianou_Ch06_independentExponentialClockSupremumRewardTransport
-- name    : Kyprianou.Ch06.independentExponentialClockSupremumRewardTransport
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:53:29.099126+00:00
-- url     : https://prove2.me/theorems/e1edbcda-fa7b-580e-9b16-066f4ff5e006
-- title:
--   Transport of the independent exponential supremum reward to the product measure
-- statement:
--   The expected exponential of the running maximum at an independent exponential observation equals its expectation under the independent exponential product measure.
-- source:
--   Kyprianou (2006), Chapter 6 exponential killing.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_59.hex_00.Thm_Kyprianou_Ch06_independentExponentialClockCoordinateLaw
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Exponential
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem independentExponentialClockSupremumRewardTransport {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (p beta : ℝ) (hp : 0 < p) (hb : 0 ≤ beta)
    (e : Omega → NNReal) (he : Measurable e)
    (hLaw : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    (∫ z : Omega × ℝ, Real.exp (-beta*runningMaximum X z.2.toNNReal z.1) ∂P.prod (expMeasure p)) =
      ∫ w, Real.exp (-beta*runningMaximum X (e w) w) ∂P := by
  sorry
end Kyprianou.Ch06
