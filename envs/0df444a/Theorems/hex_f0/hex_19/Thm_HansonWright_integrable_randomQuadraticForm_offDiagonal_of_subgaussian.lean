-- Prove2me | Theorems.hex_f0.hex_19.Thm_HansonWright_integrable_randomQuadraticForm_offDiagonal_of_subgaussian
-- name    : HansonWright.integrable_randomQuadraticForm_offDiagonal_of_subgaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:29.762906+00:00
-- url     : https://prove2.me/theorems/f0194cd7-5878-54ed-a11e-a5e7968dfb8c
-- title:
--   Hanson Wright: integrable random Quadratic Form off Diagonal of subgaussian
-- statement:
--   The Hanson Wright construction uses the integrable random Quadratic Form off Diagonal of subgaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2884-L2906
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2884-L2906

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

theorem HansonWright.integrable_randomQuadraticForm_offDiagonal_of_subgaussian {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ) :
    Integrable (randomQuadraticForm (offDiagonalMatrix A) X) μ := by sorry
