-- Prove2me | Theorems.hex_eb.hex_f6.Thm_HansonWright_integral_exp_inner_toEuclideanCLM_randomVector_prod_le
-- name    : HansonWright.integral_exp_inner_toEuclideanCLM_randomVector_prod_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:49.748159+00:00
-- url     : https://prove2.me/theorems/ebf618d3-f58a-5516-84fd-5f282dbcd0bf
-- title:
--   Hanson Wright: integral exp inner to Euclidean CLM random Vector prod le
-- statement:
--   The Hanson Wright construction uses the integral exp inner to Euclidean CLM random Vector prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3489-L3554
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3489-L3554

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

theorem HansonWright.integral_exp_inner_toEuclideanCLM_randomVector_prod_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K l : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall : (K ^ 2 * l ^ 2 / 2) * K ^ 2 * operatorNorm A ^ 2 * exp 1 ≤ 1 / 2) :
    ∫ p : Ω × Ω,
        exp (l * inner ℝ
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X p.1))
          (randomVector X p.2)) ∂(μ.prod μ) ≤
      exp (exp 1 ^ 2 * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2) := by sorry
