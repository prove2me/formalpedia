-- Prove2me | Theorems.hex_eb.hex_b2.Thm_Kyprianou_Ch06_Bridges_excursionStoppedPathCoordinatesMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.excursionStoppedPathCoordinatesMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:16:54.991578+00:00
-- url     : https://prove2.me/theorems/ebb27771-4641-598c-a771-593ff1295140
-- title:
--   Measurable stopped excursion path and lifetime
-- statement:
--   Apply the proved arbitrary random-time running maximum and evaluation theorems at the inverse endpoints and elapsed times; complete the measure and use measurable piecewise functions.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Measurability of the lifetime and all stopped-path coordinates from
measurable inverse endpoints, including an infinite right endpoint. -/
theorem Kyprianou.Ch06.Bridges.excursionStoppedPathCoordinatesMeasurableV2 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (a b : Omega → WithTop NNReal) (ha : AEMeasurable a P) (hb : AEMeasurable b P) :
    let life : Omega → WithTop NNReal := fun w => if b w = ⊤ then ⊤ else
      (((b w).untopD 0 - (a w).untopD 0 : NNReal) : WithTop NNReal)
    let path := fun w r => if life w ≠ ⊤ ∧ (life w).untopD 0 ≤ r then
        runningMaximum X ((b w).untopD 0) w - runningMaximum X ((a w).untopD 0) w
      else X ((a w).untopD 0 + r) w - runningMaximum X ((a w).untopD 0) w
    Measurable life ∧ Measurable path := by
  sorry
