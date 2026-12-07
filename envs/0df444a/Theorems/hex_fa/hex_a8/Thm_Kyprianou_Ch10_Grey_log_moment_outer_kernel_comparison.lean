-- Prove2me | Theorems.hex_fa.hex_a8.Thm_Kyprianou_Ch10_Grey_log_moment_outer_kernel_comparison
-- name    : Kyprianou.Ch10.Grey.log_moment_outer_kernel_comparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T18:58:29.042478+00:00
-- url     : https://prove2.me/theorems/faa8cecd-8d4c-538c-a42f-0fba70d7d3dd
-- title:
--   The large-jump log kernel is comparable to the logarithm
-- statement:
--   A fixed logarithmic shift controls the large arguments, and the quadratic bound covers the remaining compact range.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set

theorem Kyprianou.Ch10.Grey.log_moment_outer_kernel_comparison (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 < z →
    let H := ∫ r in Ioc (0 : ℝ) (a*z), (Real.exp (-r) - 1 + r) / r^2 ∂volume
    H ≤ Real.log z + C ∧ Real.log z ≤ 2*H+C := by sorry
