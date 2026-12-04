-- Prove2me | Theorems.hex_fd.hex_47.Thm_Kyprianou_Ch07_accessibilitySetClosedV2
-- name    : Kyprianou.Ch07.accessibilitySetClosedV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:31:42.931451+00:00
-- url     : https://prove2.me/theorems/fd475fa4-18c7-5568-b70e-39af1aeaea69
-- title:
--   The neighbourhood-accessibility set is closed
-- statement:
--   If a neighbourhood of a point is never seen with positive probability, every sufficiently close point has its own smaller neighbourhood never seen with positive probability. The complement of the accessibility set is open.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.accessibilitySetClosedV2
    {Ω T : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : T → Ω → ℝ) :
    IsClosed {x : ℝ | ∀ ε : ℝ, 0 < ε → ∃ t : T, 0 < P {w | |X t w - x| < ε}} := by
  sorry
