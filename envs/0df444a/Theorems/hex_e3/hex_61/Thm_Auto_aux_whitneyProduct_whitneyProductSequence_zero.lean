-- Prove2me | Theorems.hex_e3.hex_61.Thm_Auto_aux_whitneyProduct_whitneyProductSequence_zero
-- name    : Auto.aux_whitneyProduct_whitneyProductSequence_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:46.494277+00:00
-- url     : https://prove2.me/theorems/e36162e6-dbec-49a1-817c-afd51068b4a6
-- title:
--   Auto: aux whitney Product whitney Product Sequence zero
-- statement:
--   The Auto construction uses the aux whitney Product whitney Product Sequence zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6552-L6556
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6552-L6556

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitneyProduct_whitneyProductSequence_zero (a : ℤ → ℝ) :
    aux_whitneyProductSequence (0 : SchwartzMap ℝ ℝ) a = 0 := by sorry
