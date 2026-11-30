-- Prove2me | Theorems.hex_dd.hex_1c.Thm_Auto_aux_uniPairDensity_support
-- name    : Auto.aux_uniPairDensity_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:15.722365+00:00
-- url     : https://prove2.me/theorems/dd1cdc89-c714-5837-b03d-12f2ea061094
-- title:
--   Auto: aux uni Pair Density support
-- statement:
--   The Auto construction uses the aux uni Pair Density support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L321-L327
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L321-L327

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_uniPairDensity_support :
    Function.support aux_uniPairDensity ⊆
      Set.Icc (-1 + (1 / 64 : ℝ)) (1 - 1 / 64) := by sorry
