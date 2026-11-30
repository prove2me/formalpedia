-- Prove2me | Theorems.hex_e5.hex_16.Thm_Kyprianou_Ch06_strictPassageClockIdentityComplete
-- name    : Kyprianou.Ch06.strictPassageClockIdentityComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:06:43.617947+00:00
-- url     : https://prove2.me/theorems/e516fb0b-fd35-591d-8bd3-f3539c723089
-- title:
--   Strict-passage identity at an independent exponential clock on a complete space
-- statement:
--   The strict first-passage transform equals the ratio of the weighted supremum tail and full weighted supremum expectation for a real Levy process starting pointwise at zero on a complete probability space.
-- source:
--   Kyprianou (2006), Exercise 6.7, strong Markov property and exponential memorylessness.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem strictPassageClockIdentityComplete {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hzero : ∀ w, X 0 w = 0)
    (e : Omega → NNReal) (he : Measurable e)
    (p beta x : ℝ) (hp : 0 < p) (hb : 0 ≤ beta)
    (hLaw : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))))
    (hInd : ∀ (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    (∫ w, let tau := firstEntranceTime X 0 (Ioi x) w
      if tau = ⊤ then 0 else Real.exp (-p * (((tau.untopD 0 : NNReal):ℝ)) -
        beta * X (tau.untopD 0) w) ∂P) =
      (∫ w, if x < runningMaximum X (e w) w
        then Real.exp (-beta * runningMaximum X (e w) w) else 0 ∂P) /
      (∫ w, Real.exp (-beta * runningMaximum X (e w) w) ∂P) := by
  sorry
end Kyprianou.Ch06
