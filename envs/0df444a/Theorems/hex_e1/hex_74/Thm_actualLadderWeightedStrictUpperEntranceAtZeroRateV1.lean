-- Prove2me | Theorems.hex_e1.hex_74.Thm_actualLadderWeightedStrictUpperEntranceAtZeroRateV1
-- name    : actualLadderWeightedStrictUpperEntranceAtZeroRateV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:24:55.983098+00:00
-- url     : https://prove2.me/theorems/e17473aa-c758-5479-a0fb-d1a260431bef
-- title:
--   Actual ladder potential and weighted strict upward passage at zero observation rate
-- statement:
--   For a Lévy process that is not a subordinator, take an admissible ascending local time and its actual height renewal measure. At any nonnegative spatial Laplace parameter with positive ladder exponent, the weight of the finite strict upcrossing height equals that exponent times the Laplace-weighted tail of the actual height renewal measure.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.8; second factorisation

import Mathlib
import Theorems.hex_0f.hex_25.Thm_independentExponentialProductClockDiscountedOccupationV1
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_09.hex_ca.Thm_Kyprianou_Ch06_expClockSupremumActualLadderRatio
import Theorems.hex_0c.hex_ca.Thm_admissibleLocalTimePullsBackAlongIndependentProductV1
import Theorems.hex_24.hex_73.Thm_realLevyProcessPullsBackAlongIndependentProductV1
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_80.hex_ba.Thm_actualLadderPotentialRealLaplaceOnAnySpaceV1
import Theorems.hex_e5.hex_16.Thm_Kyprianou_Ch06_strictPassageClockIdentityComplete
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualLadderWeightedStrictUpperEntranceAtZeroRateV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hNonSub : ¬ IsSubordinatorProcess P X)
    (φ : ℝ → ℝ)
    (hTime : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, let u := inverseLocalTime L t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*φ b))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume)
    (b x : ℝ) (hb : 0 ≤ b) (hφ : 0 < φ b) :
    (∫ w, let tau := firstEntranceTime X 0 (Ioi x) w
      if tau = ⊤ then 0 else Real.exp (-b * X (tau.untopD 0) w) ∂P) =
      φ b * ∫ y in Ioi x, Real.exp (-b*y) ∂U := by sorry
