-- Prove2me | Theorems.hex_f2.hex_d5.Thm_HansonWright_cosh_taylor_term_le
-- name    : HansonWright.cosh_taylor_term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:40:02.129146+00:00
-- url     : https://prove2.me/theorems/f2d5e358-2eb8-5c1a-ac03-771d673fe430
-- title:
--   Hanson Wright: cosh taylor term le
-- statement:
--   Each nonnegative Taylor term of `cosh` is bounded by `cosh` itself.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L893-L903
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L893-L903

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

theorem HansonWright.cosh_taylor_term_le (y : ℝ) (m : ℕ) :
    y ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤ cosh y := by sorry
