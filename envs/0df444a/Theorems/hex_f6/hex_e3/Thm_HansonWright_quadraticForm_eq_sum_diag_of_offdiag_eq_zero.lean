-- Prove2me | Theorems.hex_f6.hex_e3.Thm_HansonWright_quadraticForm_eq_sum_diag_of_offdiag_eq_zero
-- name    : HansonWright.quadraticForm_eq_sum_diag_of_offdiag_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:25.403051+00:00
-- url     : https://prove2.me/theorems/f6e36937-a5a5-56f9-bbde-7013b1b21a39
-- title:
--   Hanson Wright: quadratic Form eq sum diag of offdiag eq zero
-- statement:
--   The Hanson Wright construction uses the quadratic Form eq sum diag of offdiag eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2723-L2737
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2723-L2737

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

theorem HansonWright.quadraticForm_eq_sum_diag_of_offdiag_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hA_diag : ∀ i j, i ≠ j → A i j = 0) :
    quadraticForm A x = ∑ i, A i i * x i ^ 2 := by sorry
