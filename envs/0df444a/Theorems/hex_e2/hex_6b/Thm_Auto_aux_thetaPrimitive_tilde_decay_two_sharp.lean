-- Prove2me | Theorems.hex_e2.hex_6b.Thm_Auto_aux_thetaPrimitive_tilde_decay_two_sharp
-- name    : Auto.aux_thetaPrimitive_tilde_decay_two_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:06.668138+00:00
-- url     : https://prove2.me/theorems/e26bf074-885c-5d37-87f4-609f04328598
-- title:
--   Auto: aux theta Primitive tilde decay two sharp
-- statement:
--   The Auto construction uses the aux theta Primitive tilde decay two sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3753-L3800
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3753-L3800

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

theorem Auto.aux_thetaPrimitive_tilde_decay_two_sharp (b : windowBasedBumpFunctions) (u : ℝ) :
    |windowBasedBumpFunctions.thetaTilde b u| ≤
      (2 : ℝ) ^ 7 * C_uniPair * bracketBump u ^ 2 := by sorry
