-- Prove2me | Theorems.hex_f8.hex_35.Thm_Kyprianou_Ch06_continuousKilledTimeRectangle
-- name    : Kyprianou.Ch06.continuousKilledTimeRectangle
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:35:43.840438+00:00
-- url     : https://prove2.me/theorems/f83591ed-5aea-5220-8d24-521e4fb966c5
-- title:
--   Continuous clock killed inverse time rectangle law
-- statement:
--   For any admissible continuous local time, the killed inverse-time increment is independent of the preceding inverse time and running maximum on survival, with the fresh inverse clock law. No completeness or compatibility condition on the original filtration is required.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_f5.hex_52.Thm_Kyprianou_Ch06_continuousKilledTimeRectangleOnCompleteSpace
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousKilledTimeRectangle {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∀ (s t : NNReal) (A : Set (NNReal × ℝ)) (B : Set NNReal),
      MeasurableSet A → MeasurableSet B →
      P {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧
        (((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A ∧
        (inverseLocalTime L (s+t) w).untopD 0 -
          (inverseLocalTime L s w).untopD 0 ∈ B)} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        ((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A} *
      P {w | inverseLocalTime L t w ≠ ⊤ ∧
        (inverseLocalTime L t w).untopD 0 ∈ B} := by
  sorry
end Kyprianou.Ch06
