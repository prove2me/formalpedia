-- Prove2me | Theorems.hex_ef.hex_32.Thm_Auto_aux_thetaPrimitive_T_tilde_decay_N
-- name    : Auto.aux_thetaPrimitive_T_tilde_decay_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:05:00.348806+00:00
-- url     : https://prove2.me/theorems/ef327119-1f40-542f-9848-a4f3a4087880
-- title:
--   Auto: aux theta Primitive T tilde decay N
-- statement:
--   The Auto construction uses the aux theta Primitive T tilde decay N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4256-L4292
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4256-L4292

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

theorem Auto.aux_thetaPrimitive_T_tilde_decay_N (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_two : 2 ≤ N) (hN_uni : N < N_uniPair) (u : ℝ) :
    |aux_sd_T (windowBasedBumpFunctions.thetaTilde b) u| ≤
      C_thetaPrimitive N * bracketBump u ^ N := by sorry
