-- Prove2me | Theorems.hex_e4.hex_39.Thm_Auto_aux_zpow_neg_nat_tendsto_zero_within
-- name    : Auto.aux_zpow_neg_nat_tendsto_zero_within
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:28.118254+00:00
-- url     : https://prove2.me/theorems/e439d0a1-5145-414e-a6ad-8634768bb023
-- title:
--   Auto: aux zpow neg nat tendsto zero within
-- statement:
--   The Auto construction uses the aux zpow neg nat tendsto zero within property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L939-L955
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L939-L955

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_zpow_neg_nat_tendsto_zero_within :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N : ℤ))) atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by sorry
