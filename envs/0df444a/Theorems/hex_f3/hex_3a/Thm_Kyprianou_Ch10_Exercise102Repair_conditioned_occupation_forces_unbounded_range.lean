-- Prove2me | Theorems.hex_f3.hex_3a.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_occupation_forces_unbounded_range
-- name    : Kyprianou.Ch10.Exercise102Repair.conditioned_occupation_forces_unbounded_range
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:33:41.684639+00:00
-- url     : https://prove2.me/theorems/f33ac34b-dfb8-5fa7-b7af-0218bf4b01af
-- title:
--   A nonnegative path with this occupation density has unbounded upper range
-- statement:
--   Use the finite expected occupation on each bounded window and a countable union of confinement null events.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

open scoped NNReal

theorem Kyprianou.Ch10.Exercise102Repair.conditioned_occupation_forces_unbounded_range {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (Z : ℝ → Ω → ℝ) (W : ℝ≥0 → ℝ) (hW : Continuous W) (hWn : ∀ a, 0 ≤ W a)
    (x : ℝ) (hx : 0 < x)
    (hNonneg : ∀ᵐ w ∂Q, ∀ t : ℝ, 0 ≤ t → 0 ≤ Z t w)
    (hOcc : ∀ b : ℝ, 0 ≤ b →
       (∫⁻ t in Ici (0 : ℝ), Q {w | Z t w ∈ Icc (0 : ℝ) b}) =
        ∫⁻ y in Icc (0 : ℝ) b, ENNReal.ofReal ((y/x) *
         (W (Real.toNNReal y) - (if y < x then 0 else W (Real.toNNReal (y-x)))))) :
    ∀ᵐ w ∂Q, ∀ b : ℝ, ∃ t : ℝ, 0 ≤ t ∧ b < Z t w := by sorry
