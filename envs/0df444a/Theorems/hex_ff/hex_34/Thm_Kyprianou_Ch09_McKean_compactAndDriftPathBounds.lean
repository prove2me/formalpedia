-- Prove2me | Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
-- name    : Kyprianou.Ch09.McKean.compactAndDriftPathBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:38.281047+00:00
-- url     : https://prove2.me/theorems/ff3495aa-1419-5c6b-816e-5c82a949e505
-- title:
--   Compact extrema and drift-controlled full-path bounds for càdlàg paths
-- statement:
--   A real càdlàg path is bounded above and below on every finite closed time interval. An actual path tending to plus infinity is bounded below over the whole horizon; its negative-drift counterpart is bounded above.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith

open Set Filter Bornology
open scoped NNReal Topology
set_option autoImplicit false

/-- Càdlàg paths have bounded compact-horizon extrema. Positive drift
to infinity bounds the full path from below, and negative drift to
minus infinity bounds the full path from above. -/

theorem Kyprianou.Ch09.McKean.compactAndDriftPathBounds (f : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t, ∃ l : ℝ, Tendsto f (𝓝[Iio t] t) (𝓝 l)) :
    (∀ T : ℝ≥0, BddBelow (f '' Icc 0 T) ∧ BddAbove (f '' Icc 0 T)) ∧
      (Tendsto f atTop atTop → BddBelow (range f)) ∧
      (Tendsto f atTop atBot → BddAbove (range f)) := by sorry
