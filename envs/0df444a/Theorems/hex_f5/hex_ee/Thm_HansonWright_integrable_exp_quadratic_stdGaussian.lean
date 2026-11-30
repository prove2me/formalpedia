-- Prove2me | Theorems.hex_f5.hex_ee.Thm_HansonWright_integrable_exp_quadratic_stdGaussian
-- name    : HansonWright.integrable_exp_quadratic_stdGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:59.134248+00:00
-- url     : https://prove2.me/theorems/f5eec25d-d21a-5713-93c8-07cecad44f33
-- title:
--   Hanson Wright: integrable exp quadratic std Gaussian
-- statement:
--   Gaussian square-form integrability for a positive symmetric operator, under the
--   strict version of the same coordinate smallness condition.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2008-L2072
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2008-L2072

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

theorem HansonWright.integrable_exp_quadratic_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : E →L[ℝ] E) (hTpos : T.toLinearMap.IsPositive) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsmall : ∀ i : Fin (Module.finrank ℝ E),
      θ * hTpos.isSymmetric.eigenvalues rfl i * exp 1 < 1) :
    Integrable (fun x : E => exp (θ * inner ℝ (T x) x)) (stdGaussian E) := by sorry
