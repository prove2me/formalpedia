-- Prove2me | Theorems.hex_ed.hex_a3.Thm_HansonWright_integral_even_taylor_term_le_of_hasSubgaussianMGF
-- name    : HansonWright.integral_even_taylor_term_le_of_hasSubgaussianMGF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:40:03.914873+00:00
-- url     : https://prove2.me/theorems/eda380f2-a106-51bb-bb83-fa12b4523ad8
-- title:
--   Hanson Wright: integral even taylor term le of has Subgaussian MGF
-- statement:
--   Sub-Gaussian MGF control bounds every integrated even Taylor term.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L906-L944
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L906-L944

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

theorem HansonWright.integral_even_taylor_term_le_of_hasSubgaussianMGF {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (t : ℝ) (m : ℕ) :
    ∫ ω, (t * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ
      ≤ exp ((c : ℝ) * t ^ 2 / 2) := by sorry
