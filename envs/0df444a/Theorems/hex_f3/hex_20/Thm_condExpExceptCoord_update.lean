-- Prove2me | Theorems.hex_f3.hex_20.Thm_condExpExceptCoord_update
-- name    : condExpExceptCoord_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:16.828549+00:00
-- url     : https://prove2.me/theorems/f320936f-8700-5cbf-a37c-0d26bc80ac34
-- title:
--   cond Exp Except Coord update: cond Exp Except Coord update
-- statement:
--   E^{(i)}f is constant in coordinate i: changing x_i doesn't affect the value
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L79-L85
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L79-L85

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
omit [∀ (i : Fin n), IsProbabilityMeasure (μs i)]

theorem condExpExceptCoord_update (x : Fin n → Ω) (y : Ω) :
    condExpExceptCoord (μs := μs) i f (Function.update x i y) =
    condExpExceptCoord (μs := μs) i f x := by sorry
