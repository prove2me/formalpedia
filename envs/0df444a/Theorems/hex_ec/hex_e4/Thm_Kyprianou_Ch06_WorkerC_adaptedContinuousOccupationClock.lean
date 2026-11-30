-- Prove2me | Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
-- name    : Kyprianou.Ch06.WorkerC.adaptedContinuousOccupationClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:12:29.465465+00:00
-- url     : https://prove2.me/theorems/ece45117-7d6d-5bcb-81af-bfa3487d3ddd
-- title:
--   Adapted continuous maximum occupation clock in the original filtration
-- statement:
--   For a continuous maximum local time, maximum-contact occupation has a version adapted to the original filtration, with nondecreasing one-Lipschitz paths starting at zero on every sample point. Almost surely the version agrees at every time with both the physical occupation measure and the occupation integral. No completeness or right continuity of the filtration is required.
-- source:
--   Kyprianou Chapter 6, Theorem 6.8

import Theorems.hex_10.hex_bc.Thm_Kyprianou_Ch06_WorkerC_clockLeftContactProgressiveDetector
import Theorems.hex_a6.hex_76.Thm_Kyprianou_Ch06_WorkerC_physicalTimeMeasureInterval
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Lipschitz
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- A raw-filtration adapted version of contact occupation with globally
monotone, one-Lipschitz sample paths, without usual filtration assumptions. -/

theorem Kyprianou.Ch06.WorkerC.adaptedContinuousOccupationClock {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsContinuousLocalTimeAtMaximum P F X L) :
    let mu := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
    ∃ A : NNReal → Omega → NNReal,
      (∀ t, @Measurable Omega NNReal (F t) inferInstance (A t)) ∧
      (∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧ LipschitzWith 1 (fun t => A t w)) ∧
      (∀ᵐ w ∂P, ∀ t, (A t w : ENNReal) = mu (MaximumContactTimes X w ∩ Icc 0 t)) ∧
      ∀ᵐ w ∂P, ∀ t, (A t w : Real) =
        ∫ s in Icc 0 t, if X s w = runningMaximum X s w then (1 : Real) else 0 ∂mu := by
  sorry
