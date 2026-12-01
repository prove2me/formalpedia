-- Prove2me | Theorems.hex_e8.hex_8a.Thm_Kyprianou_Ch06_WorkerC3_combinedOccupationClockInverseContact
-- name    : Kyprianou.Ch06.WorkerC3.combinedOccupationClockInverseContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:02:00.606211+00:00
-- url     : https://prove2.me/theorems/e88a8790-76b3-5324-8bb1-bfbe2c1ba702
-- title:
--   The sum of local time and maximum occupation has a contact inverse stopping time
-- statement:
--   In the negative-irregular case, ordinary maximum occupation is itself a continuous maximum local-time clock. The sum of it and the given clock has an inverse that admits a stopping-time version in the right-envelope filtration, and this inverse occurs at maximum contact almost surely.
-- source:
--   Combined-clock inverse stopping-time result, using the occupation-clock construction and its raw-filtration contact property.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_09.hex_56.Thm_Kyprianou_Ch06_WorkerC3_occupationClockIsContinuousMaximumLocalTime
import Theorems.hex_84.hex_56.Thm_Kyprianou_Ch06_WorkerC3_commonClockInverseStoppedContactVersionWithoutCompleteness
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC3.combinedOccupationClockInverseContact
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0))
    (r : NNReal) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
      let C (t : NNReal) (w : Omega) := L t w + A t w
      ∃ T : Omega → WithTop NNReal,
        IsStopTime G T ∧
        (∀ᵐ w ∂P, T w = inverseLocalTime C r w) ∧
        P {w | T w ≠ ⊤ ∧
          X ((T w).untopD 0) w ≠ runningMaximum X ((T w).untopD 0) w} = 0 := by
  sorry
