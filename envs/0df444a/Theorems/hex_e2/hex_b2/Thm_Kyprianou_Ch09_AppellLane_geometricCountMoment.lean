-- Prove2me | Theorems.hex_e2.hex_b2.Thm_Kyprianou_Ch09_AppellLane_geometricCountMoment
-- name    : Kyprianou.Ch09.AppellLane.geometricCountMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:19:57.625537+00:00
-- url     : https://prove2.me/theorems/e2b24cf8-a0df-5b77-9f05-f8da82c4fa53
-- title:
--   Polynomial moments of a geometrically dominated count
-- statement:
--   For a counting measure on the nonnegative integers with point masses bounded by r raised to their index, 0<r<1, all nonnegative integral powers of one plus the count have finite expectation.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

/-- A count dominated by geometric weights has all shifted power moments. -/

theorem Kyprianou.Ch09.AppellLane.geometricCountMoment (μ : Measure ℕ) (r : ℝ) (hr : 0 < r) (h1 : r < 1) (n : ℕ)
    (hμ : ∀ m : ℕ, μ {m} ≤ ENNReal.ofReal (r^m)) :
    (∫⁻ m, ENNReal.ofReal (((m : ℝ) + 1)^n) ∂μ) < ⊤ := by sorry
