-- Prove2me | Theorems.hex_f2.hex_72.Thm_Convexity_StdSimplex_integral_coordinateMeasure
-- name    : Convexity.StdSimplex.integral_coordinateMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:55:55.781697+00:00
-- url     : https://prove2.me/theorems/f2724727-f039-4e72-8852-446779d77158
-- title:
--   Std Simplex: integral coordinate Measure
-- statement:
--   Integrating an ambient function over the intrinsic simplex is precisely the
--   existing restricted hyperplane integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/IntrinsicMeasure.lean#L70-L74
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/IntrinsicMeasure.lean#L70-L74

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]

theorem Convexity.StdSimplex.integral_coordinateMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ι → ℝ) → E) :
    ∫ s, f (coordinates s) ∂(coordinateMeasure (ι := ι)) =
      ∫ u in coordinateSet ℝ ι, f u ∂stdSimplexMeasure := by sorry
