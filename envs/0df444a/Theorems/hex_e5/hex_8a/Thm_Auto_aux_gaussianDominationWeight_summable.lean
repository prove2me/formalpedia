-- Prove2me | Theorems.hex_e5.hex_8a.Thm_Auto_aux_gaussianDominationWeight_summable
-- name    : Auto.aux_gaussianDominationWeight_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:59:10.767428+00:00
-- url     : https://prove2.me/theorems/e58aa374-840f-5ae0-8279-11bac14be716
-- title:
--   Auto: aux gaussian Domination Weight summable
-- statement:
--   The Auto construction uses the aux gaussian Domination Weight summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5622-L5649
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5622-L5649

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

theorem Auto.aux_gaussianDominationWeight_summable :
    Summable aux_gaussianDominationWeight := by sorry
