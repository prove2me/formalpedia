-- Prove2me | Theorems.hex_e1.hex_29.Thm_Auto_aux_windowRescale_integral_norm_eq
-- name    : Auto.aux_windowRescale_integral_norm_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:35.117962+00:00
-- url     : https://prove2.me/theorems/e129fd6c-c9af-5189-b66b-c6d781de26e9
-- title:
--   Auto: aux window Rescale integral norm eq
-- statement:
--   The Auto construction uses the aux window Rescale integral norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1821-L1838
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1821-L1838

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

theorem Auto.aux_windowRescale_integral_norm_eq (phi : SchwartzMap ℝ ℝ)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, ‖aux_windowRescale phi t x‖) = ∫ y : ℝ, ‖phi y‖ := by sorry
