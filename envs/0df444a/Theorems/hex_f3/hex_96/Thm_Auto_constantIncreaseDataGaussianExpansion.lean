-- Prove2me | Theorems.hex_f3.hex_96.Thm_Auto_constantIncreaseDataGaussianExpansion
-- name    : Auto.constantIncreaseDataGaussianExpansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:29.363124+00:00
-- url     : https://prove2.me/theorems/f396d9e6-4c63-5e7f-a145-6c05a1631444
-- title:
--   Auto: constant Increase Data Gaussian Expansion
-- statement:
--   **Lemma (constant $C_{\text{Gaussian domination - reduction variant}}$).**
--
--   $$
--   C_{\text{Gaussian domination - reduction variant}}
--   <\tfrac{123}{128}2^{91}<2^{91}.
--   $$
--
--   See also `Auto.increaseDataGaussianExpansion`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5713-L5742
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5713-L5742

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.constantIncreaseDataGaussianExpansion :
    C_increaseDataGaussianExpansion < (123 / 128 : ℝ) * (2 : ℝ) ^ (91 : ℕ) := by sorry
