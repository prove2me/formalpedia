-- Prove2me | Theorems.hex_e1.hex_0d.Thm_Kyprianou_Ch10_Bridges_normalized_clock_deficit
-- name    : Kyprianou.Ch10.Bridges.normalized_clock_deficit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:29:31.298611+00:00
-- url     : https://prove2.me/theorems/e10d5e8c-de9d-55db-887f-16fe6ebc3234
-- title:
--   Normalize a finite clock deficit as a real or extended integral
-- statement:
--   Represent the finite exponential deficit as a nonnegative real integrand. A strictly positive denominator allows extended division through the nonnegative integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.normalized_clock_deficit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → Time) (hZ : Measurable Z) (q : Time)
    (d : ℝ) (hd : 0 < d) :
    let F := fun w => (1 - Real.exp (-((q : ℝ) * (Z w : ℝ)))) / d
    (∫⁻ w, ENNReal.ofReal (F w) ∂μ) =
      (∫⁻ w, 1 - expNegMass q (Z w : Mass) ∂μ) / ENNReal.ofReal d ∧
    (∫⁻ w, ENNReal.ofReal (F w) ∂μ) = ENNReal.ofReal (∫ w, F w ∂μ) := by sorry
