-- Prove2me | Theorems.hex_dd.hex_2e.Thm_Kyprianou_Ch09_AppellLane_weakPassageIffRunningMaximum
-- name    : Kyprianou.Ch09.AppellLane.weakPassageIffRunningMaximum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:49.397906+00:00
-- url     : https://prove2.me/theorems/dd2e873c-30c7-5d9d-b3b6-2bcc2c9ec7f5
-- title:
--   Finite-horizon supremum criterion for weak first passage
-- statement:
--   For a Lévy path bounded above on compact intervals, outside one null set, for every finite horizon its sup reaches or exceeds a fixed real level if and only if the first weak upcrossing of that level lies before or at the horizon.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

theorem Kyprianou.Ch09.AppellLane.weakPassageIffRunningMaximum {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hStop : ∀ a : ℝ, Kyprianou.Ch09.B1.AdmissibleStop F
      (Kyprianou.Ch09.B1.firstWeakAbove X a))
    (a : ℝ)
    (hBdd : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      BddAbove ((fun s => X s w) '' Set.Iic t)) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      a ≤ Kyprianou.Ch09.B1.pathSupAt X (t : WithTop ℝ≥0) w ↔
        Kyprianou.Ch09.B1.firstWeakAbove X a w ≤ (t : WithTop ℝ≥0) := by sorry
