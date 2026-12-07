-- Prove2me | Theorems.hex_e1.hex_e1.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_occupation_bounded_window_finite
-- name    : Kyprianou.Ch10.Exercise102Repair.conditioned_occupation_bounded_window_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:08:42.608503+00:00
-- url     : https://prove2.me/theorems/e1e1b5df-ff11-5ae4-8b3c-a62564b454ee
-- title:
--   A conditioned scale density has finite mass on bounded windows
-- statement:
--   Bound the continuous scale function on the compact window and apply the finite Lebesgue length.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.conditioned_occupation_bounded_window_finite (W : ℝ≥0 → ℝ) (hW : Continuous W) (hWn : ∀ a, 0 ≤ W a)
    (x b : ℝ) (hx : 0 < x) (hb : 0 ≤ b) :
    (∫⁻ y in Icc (0 : ℝ) b, ENNReal.ofReal ((y/x) *
      (W (Real.toNNReal y) - (if y < x then 0 else W (Real.toNNReal (y-x)))))) < ⊤ := by sorry
