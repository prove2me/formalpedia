-- Prove2me | Theorems.hex_dc.hex_96.Thm_HansonWright_exp_mul_quadraticForm_offDiagonal_le_average_cut
-- name    : HansonWright.exp_mul_quadraticForm_offDiagonal_le_average_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:40.98356+00:00
-- url     : https://prove2.me/theorems/dc9613b0-fdfa-5600-856f-b69bbdfa46c5
-- title:
--   Hanson Wright: exp mul quadratic Form off Diagonal le average cut
-- statement:
--   The Hanson Wright construction uses the exp mul quadratic Form off Diagonal le average cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L593-L632
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L593-L632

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

theorem HansonWright.exp_mul_quadraticForm_offDiagonal_le_average_cut {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (l : ℝ) :
    exp (l * quadraticForm (offDiagonalMatrix A) x) ≤
      (((Finset.univ : Finset (Fin n)).powerset).card : ℝ)⁻¹ *
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          exp (4 * l * quadraticForm (cutMatrix A s) x) := by sorry
