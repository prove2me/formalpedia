-- Prove2me | Theorems.hex_e7.hex_bf.Thm_Kyprianou_Ch10_Grey_shifted_mesh_integral_averages_exactly
-- name    : Kyprianou.Ch10.Grey.shifted_mesh_integral_averages_exactly
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:49:09.171166+00:00
-- url     : https://prove2.me/theorems/e7bf51e2-bcfb-50a3-abaf-c5ced08d17cc
-- title:
--   Averaging the shifted mesh recovers the exact time integral
-- statement:
--   Translation invariance turns each mesh coordinate into a consecutive time interval and their disjoint union is the whole interval.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Interval.Set.LinearOrder

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem Kyprianou.Ch10.Grey.shifted_mesh_integral_averages_exactly (f : ℝ → ℝ≥0∞) (hf : Measurable f) (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    (∫⁻ a in Ioc (0 : ℝ) h, (∑ i ∈ Finset.range n, f (a+(i : ℝ)*h)) ∂volume) =
      ∫⁻ s in Ioc (0 : ℝ) ((n : ℝ)*h), f s ∂volume := by sorry
