-- Prove2me | Theorems.hex_ee.hex_b1.Thm_SmallBallProbability_mgf_neg_le_inv_of_pdf_bounded
-- name    : SmallBallProbability.mgf_neg_le_inv_of_pdf_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:44.162918+00:00
-- url     : https://prove2.me/theorems/eeb1b535-0bcb-5fb7-b52f-a7c190c24492
-- title:
--   Small Ball Probability: mgf neg le inv of pdf bounded
-- statement:
--   The MGF bound for a single random variable: if X has pdf bounded by 1 supported on [0, ∞),
--       then mgf(X, -t) ≤ 1/t for t > 0. This is a corollary stated in terms of the mgf function.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SmallBallProb.lean#L203-L241
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SmallBallProb.lean#L203-L241

import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Definitions.hex_7d.hex_dc.Def_SLT_SmallBallProb
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
open SmallBallProbability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem SmallBallProbability.mgf_neg_le_inv_of_pdf_bounded
    {X : Ω → ℝ} [IsProbabilityMeasure μ] (hX : Measurable X)
    [hpdf : HasPDF X μ volume]
    (hX_nn : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hpdf_le : ∀ᵐ x ∂volume, pdf X μ volume x ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    mgf X μ (-t) ≤ 1 / t := by sorry
