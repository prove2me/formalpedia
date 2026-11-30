-- Prove2me | Theorems.hex_e6.hex_af.Thm_HansonWright_quadraticForm_offDiagonal_eq_average_cut
-- name    : HansonWright.quadraticForm_offDiagonal_eq_average_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:28.785192+00:00
-- url     : https://prove2.me/theorems/e6afad59-5966-5634-9a49-f5d0962da6f4
-- title:
--   Hanson Wright: quadratic Form off Diagonal eq average cut
-- statement:
--   The Hanson Wright construction uses the quadratic Form off Diagonal eq average cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L569-L591
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L569-L591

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

theorem HansonWright.quadraticForm_offDiagonal_eq_average_cut {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadraticForm (offDiagonalMatrix A) x =
      (4 / (((Finset.univ : Finset (Fin n)).powerset).card : ℝ)) *
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          quadraticForm (cutMatrix A s) x := by sorry
