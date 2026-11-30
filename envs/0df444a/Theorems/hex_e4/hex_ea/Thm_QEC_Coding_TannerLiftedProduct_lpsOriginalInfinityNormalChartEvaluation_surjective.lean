-- Prove2me | Theorems.hex_e4.hex_ea.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalInfinityNormalChartEvaluation_surjective
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalInfinityNormalChartEvaluation_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T08:19:12.8182+00:00
-- url     : https://prove2.me/theorems/e4eaf54e-3ce9-408b-9183-392ab64c9c67
-- title:
--   Tanner Lifted Product: lps Original Infinity Normal Chart Evaluation surjective
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Infinity Normal Chart Evaluation surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalNormalizationChartEvaluation.lean#L223-L228
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalNormalizationChartEvaluation.lean#L223-L228

import Definitions.hex_3f.hex_5c.Def_QEC_Coding_ExpanderCodes_LPSOriginalLocalMeromorphicOrder
import Definitions.hex_f2.hex_f9.Def_QEC_Coding_AlgebraicGeometry_Places_AnalyticGermEvaluation
import Definitions.hex_32.hex_cc.Def_QEC_Coding_ExpanderCodes_LPSOriginalComplexNormalCharts
import Definitions.hex_b5.hex_31.Def_QEC_Coding_ExpanderCodes_LPSOriginalNormalizationChartEvaluation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry.MeromorphicGerms Filter Topology
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N) (hN : 4 ∣ N)
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_18
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_19
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "J" => FractionRing (Polynomial ℂ)
local notation "P" => Polynomial ℂ
local notation "L" => LPSOriginalCompactMeromorphicGermRing N hN
local notation "IC0" => lpsOriginalComplexNormalZeroChart N hpos
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_26
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_27
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_28
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_30
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_31

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalInfinityNormalChartEvaluation_surjective
    (x : LPSOriginalFilledCurve N)
    (hj : 0 ≤ lpsOriginalFieldLocalOrder N hN hpos x (algebraMap P K Polynomial.X)⁻¹) :
    Function.Surjective (lpsOriginalInfinityNormalChartEvaluation N hpos hN x hj) := by sorry
