-- Prove2me | Theorems.hex_f9.hex_45.Thm_HansonWright_integral_randomQuadraticForm_offDiagonal_eq_zero
-- name    : HansonWright.integral_randomQuadraticForm_offDiagonal_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:34.218764+00:00
-- url     : https://prove2.me/theorems/f945df32-74cb-5375-9024-59cfacc3f47b
-- title:
--   Hanson Wright: integral random Quadratic Form off Diagonal eq zero
-- statement:
--   The Hanson Wright construction uses the integral random Quadratic Form off Diagonal eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2908-L2975
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2908-L2975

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

theorem HansonWright.integral_randomQuadraticForm_offDiagonal_eq_zero {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ) :
    ∫ ω, randomQuadraticForm (offDiagonalMatrix A) X ω ∂μ = 0 := by sorry
