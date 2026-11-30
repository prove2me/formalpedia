-- Prove2me | Theorems.hex_e5.hex_99.Thm_HansonWright_four_mul_card_powerset_filter_mem_notMem
-- name    : HansonWright.four_mul_card_powerset_filter_mem_notMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:21.767968+00:00
-- url     : https://prove2.me/theorems/e59934ec-7dfa-5c1a-8c0a-54e5a309aa2f
-- title:
--   Hanson Wright: four mul card powerset filter mem not Mem
-- statement:
--   The Hanson Wright construction uses the four mul card powerset filter mem not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L461-L489
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L461-L489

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

theorem HansonWright.four_mul_card_powerset_filter_mem_notMem {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    4 * (((Finset.univ : Finset (Fin n)).powerset.filter
      (fun s => i ∈ s ∧ j ∉ s)).card) =
      ((Finset.univ : Finset (Fin n)).powerset).card := by sorry
