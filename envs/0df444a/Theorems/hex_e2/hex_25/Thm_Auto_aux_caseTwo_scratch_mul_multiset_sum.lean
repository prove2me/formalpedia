-- Prove2me | Theorems.hex_e2.hex_25.Thm_Auto_aux_caseTwo_scratch_mul_multiset_sum
-- name    : Auto.aux_caseTwo.scratch_mul_multiset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:55.540133+00:00
-- url     : https://prove2.me/theorems/e22569d0-67a9-53fe-8c7f-9b6bc0f2c480
-- title:
--   aux case Two: scratch mul multiset sum
-- statement:
--   The aux case Two construction uses the scratch mul multiset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9133-L9140
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9133-L9140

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
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_mul_multiset_sum {α : Type*} (a : ℝ) (P : Multiset α)
    (g : α → ℝ) :
    a * (P.map g).sum = (P.map fun q => a * g q).sum := by sorry
