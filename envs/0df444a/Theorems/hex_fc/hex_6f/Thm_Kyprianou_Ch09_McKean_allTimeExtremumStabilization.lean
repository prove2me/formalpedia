-- Prove2me | Theorems.hex_fc.hex_6f.Thm_Kyprianou_Ch09_McKean_allTimeExtremumStabilization
-- name    : Kyprianou.Ch09.McKean.allTimeExtremumStabilization
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:59:07.521406+00:00
-- url     : https://prove2.me/theorems/fc6fbfd0-9de8-5453-9791-9dc1ebb184f3
-- title:
--   Stabilisation of all-time extrema under drift
-- statement:
--   Use eventual divergence and compact interval bounds to confine the all-time minimum or maximum to a finite initial interval.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open Set Filter
open scoped NNReal
set_option autoImplicit false

/-- A path starting at zero and drifting away from its relevant extremum
realizes the entire extremum over some compact time interval. This is
the appropriate deterministic bridge for the discount-zero horizon. -/

theorem Kyprianou.Ch09.McKean.allTimeExtremumStabilization (f : ℝ≥0 → ℝ) (h0 : f 0 = 0)
    (hBounds : ∀ T : ℝ≥0, BddBelow (f '' Icc 0 T) ∧ BddAbove (f '' Icc 0 T)) :
    (Tendsto f atTop atTop → ∃ T : ℝ≥0,
      BddBelow (range f) ∧ sInf (range f) = sInf (f '' Icc 0 T)) ∧
    (Tendsto f atTop atBot → ∃ T : ℝ≥0,
      BddAbove (range f) ∧ sSup (range f) = sSup (f '' Icc 0 T)) := by sorry
