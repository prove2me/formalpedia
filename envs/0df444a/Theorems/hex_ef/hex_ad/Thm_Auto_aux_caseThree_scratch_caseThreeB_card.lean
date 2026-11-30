-- Prove2me | Theorems.hex_ef.hex_ad.Thm_Auto_aux_caseThree_scratch_caseThreeB_card
-- name    : Auto.aux_caseThree.scratch_caseThreeB_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:33:28.142895+00:00
-- url     : https://prove2.me/theorems/efad35cd-5dbc-4e70-b5f3-a95a91c741ab
-- title:
--   aux case Three: scratch case Three B card
-- statement:
--   The aux case Three construction uses the scratch case Three B card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12797-L12798
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12797-L12798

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

theorem Auto.aux_caseThree.scratch_caseThreeB_card : scratch_caseThreeB.card = 36 := by sorry
