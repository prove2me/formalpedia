-- Prove2me | Theorems.hex_ee.hex_18.Thm_Auto_aux_uniPairTrig_u_contDiff
-- name    : Auto.aux_uniPairTrig.u_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:06:47.881421+00:00
-- url     : https://prove2.me/theorems/ee185d0f-c0fa-4094-b535-b6fa34293103
-- title:
--   aux uni Pair Trig: u cont Diff
-- statement:
--   The aux uni Pair Trig construction uses the u cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L704-L707
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L704-L707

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
open Auto.aux_uniPairTrig

theorem Auto.aux_uniPairTrig.u_contDiff {H : ℝ → ℝ} {n : ℕ∞} (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (u H) := by sorry
