-- Prove2me | Theorems.hex_e4.hex_af.Thm_Auto_aux_uniPairK_support
-- name    : Auto.aux_uniPairK_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:36.688517+00:00
-- url     : https://prove2.me/theorems/e4af4c4f-cf1a-4aa4-8366-1e8f8b494012
-- title:
--   Auto: aux uni Pair K support
-- statement:
--   The Auto construction uses the aux uni Pair K support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L295-L301
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L295-L301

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

theorem Auto.aux_uniPairK_support :
    Function.support aux_uniPairK ⊆ Set.Icc (-(1 / 64 : ℝ)) (1 / 64) := by sorry
