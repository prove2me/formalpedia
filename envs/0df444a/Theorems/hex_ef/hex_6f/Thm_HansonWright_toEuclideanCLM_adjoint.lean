-- Prove2me | Theorems.hex_ef.hex_6f.Thm_HansonWright_toEuclideanCLM_adjoint
-- name    : HansonWright.toEuclideanCLM_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:58.737151+00:00
-- url     : https://prove2.me/theorems/ef6f1ca4-786b-5856-b81a-8b0a8af613b1
-- title:
--   Hanson Wright: to Euclidean CLM adjoint
-- statement:
--   The Hanson Wright construction uses the to Euclidean CLM adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1568-L1575
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1568-L1575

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

theorem HansonWright.toEuclideanCLM_adjoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A.conjTranspose := by sorry
