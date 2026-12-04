-- Prove2me | Theorems.hex_de.hex_83.Thm_positiveCanonicalDriftImpliesCreepingAtEveryPositiveLevelV1
-- name    : positiveCanonicalDriftImpliesCreepingAtEveryPositiveLevelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:18:00.076906+00:00
-- url     : https://prove2.me/theorems/de8372ea-09b2-525f-a07a-89ebf4963f4b
-- title:
--   A positive canonical bounded-variation drift gives creeping at every positive level
-- statement:
--   The actual initial drift and the time spent at the running maximum identify a positive ascending ladder-height drift for a bounded-variation Lévy process with positive canonical drift. The creeping implication of Theorem 7.10 holds at every positive level, not just at 1.
-- source:
--   Kyprianou (2006), Exercise 7.6(ii), with level-general positive drift implication via Theorem 7.10.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_48.hex_6c.Thm_Kyprianou_Ch06_ascendingLadderTimeDriftV2
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_a9.hex_0f.Thm_realRayLadderBernsteinTripletExistsForCompatibleClockV1
import Theorems.hex_a9.hex_9d.Thm_runningMaximumInheritsPositivePartOfInitialSlopeV1
import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
import Theorems.hex_d2.hex_fa.Thm_gaussianHighFrequencyCoefficientOfRealTripletV1
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
import Theorems.hex_b2.hex_d3.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_6a.hex_cf.Thm_Kyprianou_Ch06_Bridges_closedPositiveEntranceRegularOrIrregularV2
import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
import Theorems.hex_0e.hex_ce.Thm_realSourceBoundedVariationExactInitialSlopeV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_d3.hex_1c.Thm_Kyprianou_Ch06_WorkerC_maximumOccupationProportionality
import Theorems.hex_65.hex_b8.Thm_Kyprianou_Ch06_WorkerC3_negativeIrregularPositiveOccupationEveryHorizon
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem positiveCanonicalDriftImpliesCreepingAtEveryPositiveLevelV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hBV : sigma2 = 0 ∧ (∫⁻ x in {x : ℝ | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤)
    (hDrift : 0 < b - ∫ x in {x : ℝ | |x| < 1}, x ∂Pi)
    (x : ℝ) (hx : 0 < x) :
    0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) x := by sorry
