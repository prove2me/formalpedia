-- Prove2me | Theorems.hex_e8.hex_63.Thm_completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1
-- name    : completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:25:10.727225+00:00
-- url     : https://prove2.me/theorems/e863c851-a863-5797-9cff-e302251d8c43
-- title:
--   Completed natural filtration contains null events and the actual coordinates
-- statement:
--   A completed natural filtration for the time-zero-corrected version of a real Lévy process contains all probability-zero events, and the original process is adapted. At time zero the original coordinate can differ from zero only on a null set.
-- source:
--   Kyprianou (2006), Chapter 7: compatibility of actual ladder clocks with the completed natural filtration.

import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

theorem completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (hNat : Kyprianou.Ch03.IsCompletedNaturalFiltration P
      (fun t w => if t = 0 then 0 else X t w) F) :
    (∀ (t : NNReal) (A : Set Omega), P A = 0 → MeasurableSet[F t] A) ∧
    (∀ t : NNReal, Measurable[F t] (X t)) := by sorry
