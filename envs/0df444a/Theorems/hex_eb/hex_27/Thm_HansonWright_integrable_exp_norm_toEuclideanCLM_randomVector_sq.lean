-- Prove2me | Theorems.hex_eb.hex_27.Thm_HansonWright_integrable_exp_norm_toEuclideanCLM_randomVector_sq
-- name    : HansonWright.integrable_exp_norm_toEuclideanCLM_randomVector_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:38:17.788965+00:00
-- url     : https://prove2.me/theorems/eb277eed-3346-5ac8-8e35-c5caa8080ec0
-- title:
--   Hanson Wright: integrable exp norm to Euclidean CLM random Vector sq
-- statement:
--   The Hanson Wright construction uses the integrable exp norm to Euclidean CLM random Vector sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3295-L3407
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3295-L3407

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

theorem HansonWright.integrable_exp_norm_toEuclideanCLM_randomVector_sq {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K θ : ℝ} (hθ : 0 ≤ θ)
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall : θ * K ^ 2 * operatorNorm A ^ 2 * exp 1 < 1) :
    Integrable (fun ω =>
      exp (θ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X ω)‖ ^ 2)) μ := by sorry
