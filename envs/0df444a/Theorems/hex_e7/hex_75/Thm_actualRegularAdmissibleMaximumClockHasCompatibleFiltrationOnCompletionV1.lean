-- Prove2me | Theorems.hex_e7.hex_75.Thm_actualRegularAdmissibleMaximumClockHasCompatibleFiltrationOnCompletionV1
-- name    : actualRegularAdmissibleMaximumClockHasCompatibleFiltrationOnCompletionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:22:16.029363+00:00
-- url     : https://prove2.me/theorems/e775ed93-82a8-50df-b325-ccdb594a0891
-- title:
--   Every regular admissible maximum clock admits a compatible filtration on completion
-- statement:
--   An arbitrary actual regular admissible maximum clock and the original real Lévy process can both be used on the completed original sample with a compatible complete filtration. The coordinate processes and local-time clock themselves are unchanged. The Lévy future increments in any finite time cylinder are independent of the compatible past.
-- source:
--   Kyprianou (2006), Chapter 6, Theorems 6.7, 6.8 and 6.10; used in Chapter 7, Exercise 7.5

import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Theorems.hex_46.hex_f8.Thm_continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_f7.hex_db.Thm_Kyprianou_Ch06_continuousOrMarkedLocalTimeAtMaximumV2
import Theorems.hex_35.hex_d5.Thm_Kyprianou_Ch06_WorkerC_markedContactPrefixRegeneration
import Theorems.hex_c8.hex_ec.Thm_Kyprianou_Ch06_WorkerC_markedContactPathIndependence
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_28.hex_c0.Thm_Kyprianou_Ch06_WorkerC_continuousKilledLadderIncrementRegeneration
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
import Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem actualRegularAdmissibleMaximumClockHasCompatibleFiltrationOnCompletionV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hRegular : IsRegularFor P X 0 (Ici 0))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
    let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
    IsRealLevyProcess P.completion X' ∧
    ∃ G : Filtration NNReal (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)),
      IsAdmissibleLocalTimeAtMaximum P.completion (fun t => G t) X' L' ∧
      (∀ (t : NNReal) (B : Set (NullMeasurableSpace Omega P)), P.completion B = 0 →
        @MeasurableSet (NullMeasurableSpace Omega P) (G t) B) ∧
      (∀ t : NNReal, @Measurable (NullMeasurableSpace Omega P) ℝ (G t) inferInstance (X' t)) ∧
      (∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
          (A : Fin k → Set Real) (B : Set (NullMeasurableSpace Omega P)),
        (∀ i, MeasurableSet (A i)) → @MeasurableSet (NullMeasurableSpace Omega P) (G s) B →
        P.completion {w | w ∈ B ∧
          (∀ i : Fin k, X' (s + times i) w - X' s w ∈ A i)} =
          P.completion B * P.completion {w | ∀ i : Fin k, X' (times i) w ∈ A i}) := by sorry
