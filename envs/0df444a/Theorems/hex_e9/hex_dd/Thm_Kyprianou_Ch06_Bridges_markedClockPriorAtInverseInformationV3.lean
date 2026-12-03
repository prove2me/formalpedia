-- Prove2me | Theorems.hex_e9.hex_dd.Thm_Kyprianou_Ch06_Bridges_markedClockPriorAtInverseInformationV3
-- name    : Kyprianou.Ch06.Bridges.markedClockPriorAtInverseInformationV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T15:59:53.658696+00:00
-- url     : https://prove2.me/theorems/e9ddef36-ce25-5bd2-8d49-38ee0056a21d
-- title:
--   Kyprianou.Ch06.Bridges.markedClockPriorAtInverseInformationV3
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.markedClockPriorAtInverseInformationV3 from oversized parent candidate 65bd6347055df5efe44f616f3a1439ed3bb257c441a5cf76283ec67babe79328.
-- source:
--   candidate-decomposition:1c03ca49-7e8d-54a1-be10-0c14ef98c192:65bd6347055df5efe44f616f3a1439ed3bb257c441a5cf76283ec67babe79328

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.markedClockPriorAtInverseInformationV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i})
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (s : NNReal)
    (hStop : IsStopTime F (fun w => excursionInverseClockV2 L s w))
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A)
    (hPartition : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
      Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
        {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ)) :
    MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)]
      {w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} := by sorry
