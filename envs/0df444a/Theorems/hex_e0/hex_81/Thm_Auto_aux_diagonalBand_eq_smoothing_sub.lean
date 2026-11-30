-- Prove2me | Theorems.hex_e0.hex_81.Thm_Auto_aux_diagonalBand_eq_smoothing_sub
-- name    : Auto.aux_diagonalBand_eq_smoothing_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:37.767163+00:00
-- url     : https://prove2.me/theorems/e081578c-513e-4a3d-87a9-4fe8524c68ea
-- title:
--   Auto: aux diagonal Band eq smoothing sub
-- statement:
--   The Auto construction uses the aux diagonal Band eq smoothing sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1443-L1473
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1443-L1473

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

theorem Auto.aux_diagonalBand_eq_smoothing_sub
    (M : ℤ → RealPlane → ℝ) (hM : ∀ j, MemW0 (M j)) (a : ℤ → ℝ)
    (ha : SpacedSequence a)
    (h : ℕ) (j : ℤ) :
    aux_diagonalBandKernel M a h j =
      aux_largeScaleSmoothing (M j) (rhoLowerScale a h j) -
        aux_largeScaleSmoothing (M j) (rhoUpperScale a h j) := by sorry
