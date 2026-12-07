-- Prove2me | Theorems.hex_f4.hex_b9.Thm_Kyprianou_Ch10_LampertiRepair_actual_reverse_upper_observations_are_rationally_visible
-- name    : Kyprianou.Ch10.LampertiRepair.actual_reverse_upper_observations_are_rationally_visible
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:52:53.298611+00:00
-- url     : https://prove2.me/theorems/f4b9cc8e-6857-5dad-9b61-cbe43cdb296a
-- title:
--   Every strict upper observation of the original reverse path is visible on the rational clock
-- statement:
--   The actual extended occupation inverse is right-continuous. Before the endpoint, its finite physical time and the original right-continuous positive path make the strict upper observation persist to the right.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-! Clock inversion adapted to extended-valued Chapter 10 clocks from
PaperLib/Probability/BranchingProcess/ContinuousState.lean, §4,
commit 91adefe6461210c45db016e24d90cbff62062886. The PaperLib
contributors' source is Apache-2.0. -/

theorem Kyprianou.Ch10.LampertiRepair.actual_reverse_upper_observations_are_rationally_visible (Y : Time → Mass) (A : Time → Mass) (L : Mass) (z : Time)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hBefore : ∀ t : Time, (t : Mass) < L →
      Clock.inverse A (t : Mass) ≠ ⊤ ∧ (Y (Clock.inverse A (t : Mass)).toNNReal) ≠ ⊤) :
    let V (t : Time) := if (t : Mass) < L then
      ((Y (Clock.inverse A (t : Mass)).toNNReal).toReal,0) else ((0,1) : ℝ × ℝ)
    ∀ (t : Time) (a : Mass), (V t).2 = 0 → (z : ℝ) < (V t).1 → (t : Mass) < a →
      ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
        (V (Real.toNNReal (q : ℝ))).2 = 0 ∧ (z : ℝ) < (V (Real.toNNReal (q : ℝ))).1 := by sorry
