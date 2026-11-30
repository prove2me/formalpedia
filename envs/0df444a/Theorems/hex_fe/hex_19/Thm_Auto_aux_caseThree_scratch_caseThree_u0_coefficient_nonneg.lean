-- Prove2me | Theorems.hex_fe.hex_19.Thm_Auto_aux_caseThree_scratch_caseThree_u0_coefficient_nonneg
-- name    : Auto.aux_caseThree.scratch_caseThree_u0_coefficient_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:21:07.785424+00:00
-- url     : https://prove2.me/theorems/fe19f7f3-f23c-53fb-90ed-f7b7a190ad73
-- title:
--   aux case Three: scratch case Three u0 coefficient nonneg
-- statement:
--   The aux case Three construction uses the scratch case Three u0 coefficient nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13408-L13414
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13408-L13414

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

theorem Auto.aux_caseThree.scratch_caseThree_u0_coefficient_nonneg :
    0 ≤ 9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by sorry
