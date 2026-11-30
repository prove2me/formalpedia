-- Prove2me | Theorems.hex_eb.hex_e0.Thm_condExpExceptCoord_stronglyMeasurable
-- name    : condExpExceptCoord_stronglyMeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:12.619633+00:00
-- url     : https://prove2.me/theorems/ebe0ea2a-90f1-5fae-83c2-f802d2cd7a69
-- title:
--   cond Exp Except Coord strongly Measurable: cond Exp Except Coord strongly Measurable
-- statement:
--   The conditional expectation E^{(i)}f is strongly measurable when f is strongly measurable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L61-L75
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L61-L75

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
variable (i : Fin n) (f : (Fin n → Ω) → ℝ)

theorem condExpExceptCoord_stronglyMeasurable (hf : StronglyMeasurable f) :
    StronglyMeasurable (condExpExceptCoord (μs := μs) i f) := by sorry
