-- Prove2me | Theorems.hex_ee.hex_ad.Thm_Auto_aux_caseThree_scratch_caseThree_u1_coefficient_le_u0
-- name    : Auto.aux_caseThree.scratch_caseThree_u1_coefficient_le_u0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:54:08.865656+00:00
-- url     : https://prove2.me/theorems/eead744c-5353-50ab-841c-dea891f4dce0
-- title:
--   aux case Three: scratch case Three u1 coefficient le u0
-- statement:
--   The aux case Three construction uses the scratch case Three u1 coefficient le u0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13416-L13427
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13416-L13427

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_u1_coefficient_le_u0 :
    2 * C_twoBumpEstimate 2 2 ≤
      9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by sorry
