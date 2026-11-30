-- Prove2me | Theorems.hex_f0.hex_02.Thm_HansonWright_integrable_exp_quadraticForm_cutMatrix
-- name    : HansonWright.integrable_exp_quadraticForm_cutMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:38:18.085587+00:00
-- url     : https://prove2.me/theorems/f002672b-eade-5f12-a7c6-0fb79f0f895b
-- title:
--   Hanson Wright: integrable exp quadratic Form cut Matrix
-- statement:
--   The Hanson Wright construction uses the integrable exp quadratic Form cut Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3644-L3720
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3644-L3720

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

theorem HansonWright.integrable_exp_quadraticForm_cutMatrix {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) {X : Fin n → Ω → ℝ} {K l : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall :
      (K ^ 2 * l ^ 2 / 2) * K ^ 2 * operatorNorm (cutMatrix A s) ^ 2 * exp 1 < 1) :
    Integrable
      (fun ω => exp (l * quadraticForm (cutMatrix A s) (fun i => X i ω))) μ := by sorry
