-- Prove2me | Theorems.hex_dd.hex_07.Thm_Auto_aux_gaussianWeightMoment_square_tsum
-- name    : Auto.aux_gaussianWeightMoment_square_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:01:19.697544+00:00
-- url     : https://prove2.me/theorems/dd075145-4bdb-5ec0-8b44-d527b47a03c8
-- title:
--   Auto: aux gaussian Weight Moment square tsum
-- statement:
--   The Auto construction uses the aux gaussian Weight Moment square tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5684-L5710
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5684-L5710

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

theorem Auto.aux_gaussianWeightMoment_square_tsum :
    (∑' a : ℕ, ((a : ℝ) + 1) ^ (2 : ℕ) * (17 / 24 : ℝ) ^ a) =
      23616 / 343 := by sorry
