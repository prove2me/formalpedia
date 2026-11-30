-- Prove2me | Theorems.hex_f9.hex_c6.Thm_HansonWright_exp_neg_mul_one_add_le_one
-- name    : HansonWright.exp_neg_mul_one_add_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:40:35.230512+00:00
-- url     : https://prove2.me/theorems/f9c653fa-b5a0-5ad6-b2c0-ed32168fea46
-- title:
--   Hanson Wright: exp neg mul one add le one
-- statement:
--   The linear Taylor term cancels after multiplying by `exp (-u)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1708-L1718
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1708-L1718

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

theorem HansonWright.exp_neg_mul_one_add_le_one (u : ℝ) :
    exp (-u) * (1 + u) ≤ 1 := by sorry
