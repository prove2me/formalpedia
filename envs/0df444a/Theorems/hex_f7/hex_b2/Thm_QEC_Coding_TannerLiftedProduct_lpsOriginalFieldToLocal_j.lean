-- Prove2me | Theorems.hex_f7.hex_b2.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalFieldToLocal_j
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalFieldToLocal_j
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T07:59:49.959784+00:00
-- url     : https://prove2.me/theorems/f7b2413c-19de-489c-9c0d-9bb61003ebb8
-- title:
--   Tanner Lifted Product: lps Original Field To Local j
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Field To Local j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalLocalMeromorphicOrder.lean#L146-L154
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalLocalMeromorphicOrder.lean#L146-L154

import Definitions.hex_8d.hex_e6.Def_QEC_Coding_ExpanderCodes_LPSOriginalCompactMeromorphicFunctionField
import Definitions.hex_66.hex_69.Def_QEC_Coding_AlgebraicGeometry_Places_MeromorphicGerms
import Definitions.hex_d1.hex_a9.Def_QEC_Coding_ExpanderCodes_LPSOriginalGenericCompactDifferentialComparison
import Definitions.hex_3f.hex_5c.Def_QEC_Coding_ExpanderCodes_LPSOriginalLocalMeromorphicOrder
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry.MeromorphicGerms Filter Topology
noncomputable section
variable (N : ℕ) [NeZero N] (hN : 4 ∣ N)
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalLocalChartGermTopology
variable (hpos : 0 < N)
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_125
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "J" => FractionRing (Polynomial ℂ)
local notation "P" => Polynomial ℂ
local notation "L" => LPSOriginalCompactMeromorphicGermRing N hN
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_131
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_132
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_133
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_135
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_136

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalFieldToLocal_j (x : LPSOriginalFilledCurve N) :
    lpsOriginalFieldToLocal N hN hpos x (algebraMap P K Polynomial.X) =
      lpsOriginalRepresentativeToLocal N hN x
        ⟨lpsOriginalFilledJ N,lpsOriginalFilledChartMeromorphic_j N hN⟩ := by sorry
