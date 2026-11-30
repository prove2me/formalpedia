-- Prove2me | Theorems.hex_eb.hex_3a.Thm_Auto_aux_leftBumpOne_whitney_sharp
-- name    : Auto.aux_leftBumpOne_whitney_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:37.924935+00:00
-- url     : https://prove2.me/theorems/eb3ac101-7757-5190-b108-8204a983b45a
-- title:
--   Auto: aux left Bump One whitney sharp
-- statement:
--   The numerical estimate in Lemma `Auto.constantLeftBumpOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11196-L11214
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11196-L11214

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

theorem Auto.aux_leftBumpOne_whitney_sharp {n : ℕ} (hn : 2 ≤ n) :
    C_inductPositiveTermsReductionWhitney n <
      (1397 / 2048 : ℝ) * (2 : ℝ) ^ 557 := by sorry
