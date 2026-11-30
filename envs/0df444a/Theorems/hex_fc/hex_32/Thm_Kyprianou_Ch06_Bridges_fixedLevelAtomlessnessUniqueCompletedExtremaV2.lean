-- Prove2me | Theorems.hex_fc.hex_32.Thm_Kyprianou_Ch06_Bridges_fixedLevelAtomlessnessUniqueCompletedExtremaV2
-- name    : Kyprianou.Ch06.Bridges.fixedLevelAtomlessnessUniqueCompletedExtremaV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:35:13.313129+00:00
-- url     : https://prove2.me/theorems/fc320c0c-288a-5fd8-b2da-84edecb1895b
-- title:
--   Uniqueness of completed extrema at independent exponential horizon under fixed-level atomlessness
-- statement:
--   For a real Lévy process whose marginal distribution assigns zero mass to each fixed level for almost every positive time, the completed maximum and minimum epochs at an independent exponential horizon are almost surely unique.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Theorems.hex_cd.hex_37.Thm_Kyprianou_Ch06_Bridges_exponentialClockSeparatedGapAvoidanceV2
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_df.hex_7f.Thm_Kyprianou_Ch06_Bridges_realLevyFixedTimeLeftContinuousV2
import Theorems.hex_21.hex_97.Thm_Kyprianou_Ch06_Bridges_realLevyIndependentClockLeftContinuousV2
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.fixedLevelAtomlessnessUniqueCompletedExtremaV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (e : Omega → NNReal) (p : Real)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hAtomX : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | X r.toNNReal w = x} = 0)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i}) :
    ∀ᵐ w ∂P,
      Set.Subsingleton {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u : Real) - (r : Real)| < eps ∧
          runningMaximum X (e w) w - eps < X u w} ∧
      Set.Subsingleton {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u : Real) - (r : Real)| < eps ∧
          runningMaximum (fun t w => -X t w) (e w) w - eps < -X u w} := by
  sorry
