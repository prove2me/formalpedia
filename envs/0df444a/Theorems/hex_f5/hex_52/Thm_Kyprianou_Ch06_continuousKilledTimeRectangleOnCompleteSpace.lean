-- Prove2me | Theorems.hex_f5.hex_52.Thm_Kyprianou_Ch06_continuousKilledTimeRectangleOnCompleteSpace
-- name    : Kyprianou.Ch06.continuousKilledTimeRectangleOnCompleteSpace
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:32:51.120806+00:00
-- url     : https://prove2.me/theorems/f5524392-bb27-5e9c-8e0d-b8f31cdd8af1
-- title:
--   Continuous clock killed time rectangle law on a complete probability space
-- statement:
--   For any admissible continuous local time on a complete probability space, the killed inverse time increment is independent of the preceding inverse time and maximum on survival, with the fresh inverse clock law. The original clock filtration is not required to observe the Lévy process or have independent future increments.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_e5.hex_19.Thm_Kyprianou_Ch06_continuousClockNaturalFiltrationAndPathFunctional
import Theorems.hex_f0.hex_a5.Thm_Kyprianou_Ch06_rationalCoordinateInverseFunctional
import Theorems.hex_9f.hex_21.Thm_Kyprianou_Ch06_shiftedClockRationalPathFunctional
import Theorems.hex_7e.hex_7b.Thm_Kyprianou_Ch06_rationalInverseStoppingTimeModification
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_60.hex_ee.Thm_Kyprianou_Ch05_levyStoppedTimeStateMeasurableV1
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousKilledTimeRectangleOnCompleteSpace {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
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
