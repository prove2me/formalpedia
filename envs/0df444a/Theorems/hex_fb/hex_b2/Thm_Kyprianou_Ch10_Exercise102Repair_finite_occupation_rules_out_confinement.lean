-- Prove2me | Theorems.hex_fb.hex_b2.Thm_Kyprianou_Ch10_Exercise102Repair_finite_occupation_rules_out_confinement
-- name    : Kyprianou.Ch10.Exercise102Repair.finite_occupation_rules_out_confinement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:08:33.291851+00:00
-- url     : https://prove2.me/theorems/fbb2b50a-b7a9-5daf-b579-bf5459cad194
-- title:
--   Finite expected occupation rules out permanent confinement
-- statement:
--   A positive probability of permanent confinement would contribute infinite expected occupation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem Kyprianou.Ch10.Exercise102Repair.finite_occupation_rules_out_confinement {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (Z : ℝ → Ω → ℝ) (B : Set ℝ)
    (h : (∫⁻ t in Ici (0 : ℝ), Q {w | Z t w ∈ B}) < ⊤) :
    Q {w | ∀ t : ℝ, 0 ≤ t → Z t w ∈ B} = 0 := by sorry
