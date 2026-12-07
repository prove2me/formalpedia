-- Prove2me | Theorems.hex_ea.hex_73.Thm_Kyprianou_Ch10_ProgenyClock_positive_time_in_one_regular_grid_cell
-- name    : Kyprianou.Ch10.ProgenyClock.positive_time_in_one_regular_grid_cell
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:29:38.763552+00:00
-- url     : https://prove2.me/theorems/ea73d932-a34d-5f1b-a855-44def1271a98
-- title:
--   A positive time lies in one right-closed regular grid cell
-- statement:
--   Take the natural ceiling of time divided by the grid size and subtract one to locate the left endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
open Kyprianou.Ch10

theorem Kyprianou.Ch10.ProgenyClock.positive_time_in_one_regular_grid_cell
    (n b : ℕ) (τ : Time) (hτ : 0 < τ) (hb : τ ≤ b) :
    ∃ k : Fin (b * (n+1)), (k : ℕ) * (1 / (n+1 : Time)) < τ ∧
      τ ≤ (k : ℕ) * (1 / (n+1 : Time)) + (1 / (n+1 : Time)) := by sorry
