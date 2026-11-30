-- Prove2me | Theorems.hex_e6.hex_33.Thm_Auto_constantMainBumpOneLongTwo
-- name    : Auto.constantMainBumpOneLongTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:01.042749+00:00
-- url     : https://prove2.me/theorems/e633dbf6-83ee-5232-b011-81cd026657f8
-- title:
--   Auto: constant Main Bump One Long Two
-- statement:
--   **Lemma (constant $C_{\text{lem:mainbump1\_long2}}$).**
--
--   $$
--   C_{\text{lem:mainbump1\_long2}}<\tfrac89 2^{543}<2^{543}.
--   $$
--
--   See also `Auto.mainBumpOneLongTwo`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2850-L2864
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2850-L2864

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

theorem Auto.constantMainBumpOneLongTwo {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpOneLongTwo n < (8 / 9 : ℝ) * (2 : ℝ) ^ 543 := by sorry
