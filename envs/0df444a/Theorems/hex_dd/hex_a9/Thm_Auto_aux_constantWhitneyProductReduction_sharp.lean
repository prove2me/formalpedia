-- Prove2me | Theorems.hex_dd.hex_a9.Thm_Auto_aux_constantWhitneyProductReduction_sharp
-- name    : Auto.aux_constantWhitneyProductReduction_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:14.809502+00:00
-- url     : https://prove2.me/theorems/dda9cac9-44e0-4d4b-81c5-c08a1ab7d372
-- title:
--   Auto: aux constant Whitney Product Reduction sharp
-- statement:
--   The sharp Whitney-product reduction estimate used for the first final-reduction
--   constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L654-L676
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L654-L676

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_constantWhitneyProductReduction_sharp {n : ℕ} (hn : 2 ≤ n) :
    C_inductPositiveTermsReductionWhitneyProduct n <
      (1397 / 2048 : ℝ) * (2 : ℝ) ^ 569 := by sorry
