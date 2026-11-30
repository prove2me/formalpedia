-- Prove2me | Theorems.hex_fe.hex_fd.Thm_HansonWright_coordinateMask_aemeasurable
-- name    : HansonWright.coordinateMask_aemeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:33.874984+00:00
-- url     : https://prove2.me/theorems/fefd86a9-bef5-5933-8da4-825bfe838330
-- title:
--   Hanson Wright: coordinate Mask aemeasurable
-- statement:
--   The Hanson Wright construction uses the coordinate Mask aemeasurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L258-L263
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L258-L263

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

theorem HansonWright.coordinateMask_aemeasurable {μ : Measure Ω} {n : ℕ} (s : Finset (Fin n))
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (fun ω => coordinateMask s (randomVector X ω)) μ := by sorry
