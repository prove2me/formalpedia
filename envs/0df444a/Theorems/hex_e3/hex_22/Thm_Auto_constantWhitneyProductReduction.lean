-- Prove2me | Theorems.hex_e3.hex_22.Thm_Auto_constantWhitneyProductReduction
-- name    : Auto.constantWhitneyProductReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:21:26.39766+00:00
-- url     : https://prove2.me/theorems/e3223d3c-2caa-57c0-8160-79cb47f3e1bc
-- title:
--   Auto: constant Whitney Product Reduction
-- statement:
--   **Lemma (constant $C_{\text{induct positive terms - reduction variant, Whitney, product-type}}$).**
--
--   $$
--   C_{\text{induct positive terms - reduction variant, Whitney, product-type}}
--   <2^{569}.
--   $$
--
--   See also `Auto.inductPositiveTermsReductionWhitneyProduct`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6643-L6651
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6643-L6651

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

theorem Auto.constantWhitneyProductReduction {n : ℕ} (hn : 2 ≤ n) :
    C_inductPositiveTermsReductionWhitneyProduct n < (2 : ℝ) ^ 569 := by sorry
