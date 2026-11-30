-- Prove2me | Theorems.hex_f0.hex_04.Thm_Auto_aux_thetaPrimitive_tilde_decay_two
-- name    : Auto.aux_thetaPrimitive_tilde_decay_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:47.83411+00:00
-- url     : https://prove2.me/theorems/f0042fbb-5f26-4ab6-96b0-519af2463bc0
-- title:
--   Auto: aux theta Primitive tilde decay two
-- statement:
--   The Auto construction uses the aux theta Primitive tilde decay two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3802-L3813
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3802-L3813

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

theorem Auto.aux_thetaPrimitive_tilde_decay_two (b : windowBasedBumpFunctions) (u : ℝ) :
    |windowBasedBumpFunctions.thetaTilde b u| ≤
      C_thetaPrimitive 2 * bracketBump u ^ 2 := by sorry
