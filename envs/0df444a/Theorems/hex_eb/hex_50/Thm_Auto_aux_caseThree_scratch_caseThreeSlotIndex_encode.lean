-- Prove2me | Theorems.hex_eb.hex_50.Thm_Auto_aux_caseThree_scratch_caseThreeSlotIndex_encode
-- name    : Auto.aux_caseThree.scratch_caseThreeSlotIndex_encode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:43:41.162732+00:00
-- url     : https://prove2.me/theorems/eb501d67-3559-4105-a6a5-eb44e2039dc6
-- title:
--   aux case Three: scratch case Three Slot Index encode
-- statement:
--   The aux case Three construction uses the scratch case Three Slot Index encode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12833-L12844
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12833-L12844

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

theorem Auto.aux_caseThree.scratch_caseThreeSlotIndex_encode (k : Fin 6) (e : Fin 2) (r : Fin 3) :
    scratch_caseThreeSlotIndex ((k.1 * 2 + e.1) * 3 + r.1) = ((k, e), r) := by sorry
