-- Prove2me | Theorems.hex_f2.hex_7e.Thm_HansonWright_hanson_wright_inequality_hdp
-- name    : HansonWright.hanson_wright_inequality_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:07:12.612635+00:00
-- url     : https://prove2.me/theorems/f27ed16f-0bc1-51fa-8744-118639764be1
-- title:
--   Hanson Wright: hanson wright inequality hdp
-- statement:
--   Hanson-Wright inequality in the form of Theorem 6.2.2 of HDP.
--
--   For independent mean-zero coordinates and `K = max_i ‖X_i‖_{ψ₂}`, there is an
--   absolute positive constant `c` such that the usual Hanson-Wright tail bound
--   holds for every `t ≥ 0`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L4483-L4582
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L4483-L4582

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

theorem HansonWright.hanson_wright_inequality_hdp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K : ℝ} (hK_def : K = maxSubGaussianPsi2Norm X μ) (hK : 0 < K)
    (h_indep : iIndepFun X μ)
    (hX_center : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_finite : ∀ i, HasFiniteSubGaussianPsi2Norm (X i) μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      (μ {ω | t ≤ |centeredQuadraticForm μ A X ω|}).toReal ≤
        2 * exp (-c *
          min (t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2))
            (t / (K ^ 2 * operatorNorm A))) := by sorry
