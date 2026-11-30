-- Prove2me | Theorems.hex_ef.hex_9f.Thm_Auto_rho_cmean_nonneg
-- name    : Auto.rho_cmean_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:53.41413+00:00
-- url     : https://prove2.me/theorems/ef9f0605-5c2c-48b1-ada3-c0588b4656e4
-- title:
--   Auto: rho cmean nonneg
-- statement:
--   The Auto construction uses the rho cmean nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L469-L489
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L469-L489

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

theorem Auto.rho_cmean_nonneg (N : ℕ) :
    0 ≤ C_meanFourScaleGaussianKernel N := by sorry
