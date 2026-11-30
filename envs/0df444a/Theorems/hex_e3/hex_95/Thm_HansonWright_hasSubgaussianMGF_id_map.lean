-- Prove2me | Theorems.hex_e3.hex_95.Thm_HansonWright_hasSubgaussianMGF_id_map
-- name    : HansonWright.hasSubgaussianMGF_id_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:38:09.223131+00:00
-- url     : https://prove2.me/theorems/e395820f-9985-538f-81ee-c40a2125399f
-- title:
--   Hanson Wright: has Subgaussian MGF id map
-- statement:
--   The Hanson Wright construction uses the has Subgaussian MGF id map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2254-L2260
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2254-L2260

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

theorem HansonWright.hasSubgaussianMGF_id_map {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) :
    HasSubgaussianMGF id c (μ.map X) := by sorry
