-- Prove2me | Theorems.hex_e5.hex_63.Thm_memLp_condExpExceptCoord
-- name    : memLp_condExpExceptCoord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:00.890706+00:00
-- url     : https://prove2.me/theorems/e5630a99-f970-58c9-bd62-191b619ad138
-- title:
--   mem Lp cond Exp Except Coord: mem Lp cond Exp Except Coord
-- statement:
--   Conditional expectation preserves L² membership. If f ∈ L²(μˢ), then E^{(i)}f ∈ L²(μˢ).
--       This follows from Jensen's inequality: E[(E^{(i)}f)²] ≤ E[f²].
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L971-L1071
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L971-L1071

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

theorem memLp_condExpExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 μˢ) :
    MemLp (condExpExceptCoord (μs := μs) i f) 2 μˢ := by sorry
