-- Prove2me | Theorems.hex_e5.hex_1d.Thm_HansonWright_sum_diag_sq_le_frobeniusNorm_sq
-- name    : HansonWright.sum_diag_sq_le_frobeniusNorm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:38.755713+00:00
-- url     : https://prove2.me/theorems/e51dd9eb-dbcc-5fba-8d86-98faed94360b
-- title:
--   Hanson Wright: sum diag sq le frobenius Norm sq
-- statement:
--   The Hanson Wright construction uses the sum diag sq le frobenius Norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L654-L657
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L654-L657

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]

theorem HansonWright.sum_diag_sq_le_frobeniusNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, A i i ^ 2) ≤ frobeniusNorm A ^ 2 := by sorry
