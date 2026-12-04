-- Prove2me | Theorems.hex_f7.hex_08.Thm_bivariateSubordinatorEventuallyCappedHeightGridHasExponentialMomentV1
-- name    : bivariateSubordinatorEventuallyCappedHeightGridHasExponentialMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:14:07.259484+00:00
-- url     : https://prove2.me/theorems/f708d039-5f83-5155-91e5-00d4256fc73a
-- title:
--   An eventually capped height grid gives the bivariate subordinator an exponential height moment
-- statement:
--   For a bivariate subordinator starting at zero, suppose that along equal partitions of a positive time interval, all height increments in each row eventually share one deterministic upper bound almost surely. Then the exponentiated terminal height is integrable. Stationarity and independence of increments give row factorisation.
-- source:
--   Kyprianou (2006), Exercise 7.1(i), moments of the surviving ladder height

import Theorems.hex_9e.hex_16.Thm_nonnegativeBivariateSubordinatorRealPairStationaryIndependentV1
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem bivariateSubordinatorEventuallyCappedHeightGridHasExponentialMomentV1
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Z : NNReal → Ω → NNReal × NNReal) (hZ : Kyprianou.Ch06.IsBivariateSubordinator Q Z)
    (hZ0 : ∀ w, Z 0 w = (0,0))
    (T : NNReal) (_hT : 0 < T) (C : ℝ) (hC : 0 ≤ C)
    (hCap : ∀ᵐ w ∂Q, ∀ᶠ n : ℕ in atTop, ∀ i < n+1,
       ((Z (((i+1:ℕ):NNReal)*(T/((n+1:ℕ):NNReal))) w).2:ℝ) -
         ((Z ((i:NNReal)*(T/((n+1:ℕ):NNReal))) w).2:ℝ) ≤ C) :
    Integrable (fun w => Real.exp ((Z T w).2:ℝ)) Q := by sorry
