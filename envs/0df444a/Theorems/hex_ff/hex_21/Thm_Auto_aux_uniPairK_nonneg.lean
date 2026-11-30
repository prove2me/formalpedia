-- Prove2me | Theorems.hex_ff.hex_21.Thm_Auto_aux_uniPairK_nonneg
-- name    : Auto.aux_uniPairK_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:09.063209+00:00
-- url     : https://prove2.me/theorems/ff21ff7b-6e4b-557e-86d2-15dbb244cd71
-- title:
--   Auto: aux uni Pair K nonneg
-- statement:
--   The Auto construction uses the aux uni Pair K nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L303-L304
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L303-L304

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

theorem Auto.aux_uniPairK_nonneg (x : ℝ) : 0 ≤ aux_uniPairK x := by sorry
