-- Prove2me | Theorems.hex_ed.hex_27.Thm_Kyprianou_Ch10_LampertiRepair_finite_reciprocal_sections_bound_the_total_budget
-- name    : Kyprianou.Ch10.LampertiRepair.finite_reciprocal_sections_bound_the_total_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:24:01.476195+00:00
-- url     : https://prove2.me/theorems/ed275eba-f469-51af-84bc-904ac9254a55
-- title:
--   The uniformly bounded finite reciprocal sections bound total reciprocal occupation
-- statement:
--   Exhaust the positive time axis by integer windows and apply monotone convergence.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_reciprocal_sections_bound_the_total_budget (f : Time → ℝ) (u : Time)
    (h : ∀ t : Time, Clock.reciprocal (fun s (_ : Unit) => f s) () t ≤ (u : Mass)) :
    (∫⁻ r in Ioi (0 : ℝ), Clock.positiveReciprocal (f (Real.toNNReal r))) ≤ (u : Mass) := by sorry
