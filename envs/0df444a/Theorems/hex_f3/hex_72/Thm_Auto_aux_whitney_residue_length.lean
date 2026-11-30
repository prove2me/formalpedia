-- Prove2me | Theorems.hex_f3.hex_72.Thm_Auto_aux_whitney_residue_length
-- name    : Auto.aux_whitney_residue_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:32.504205+00:00
-- url     : https://prove2.me/theorems/f372d0ed-46fe-48a0-aad6-9145c7cded66
-- title:
--   Auto: aux whitney residue length
-- statement:
--   The Auto construction uses the aux whitney residue length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5557-L5559
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5557-L5559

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

theorem Auto.aux_whitney_residue_length (J q s : ℕ) :
    q < (J + 10 - s) / 11 ↔ 11 * q + s < J := by sorry
