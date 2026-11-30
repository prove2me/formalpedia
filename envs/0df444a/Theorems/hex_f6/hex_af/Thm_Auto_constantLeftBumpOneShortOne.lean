-- Prove2me | Theorems.hex_f6.hex_af.Thm_Auto_constantLeftBumpOneShortOne
-- name    : Auto.constantLeftBumpOneShortOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:10:55.755129+00:00
-- url     : https://prove2.me/theorems/f6af6361-7709-47c3-8507-ecfa946b63d0
-- title:
--   Auto: constant Left Bump One Short One
-- statement:
--   **Lemma (constant $C_{\text{lem:leftbump1\_short1}}$).**
--
--   $$
--   C_{\text{lem:leftbump1\_short1}}
--   <2^{628}.
--   $$
--
--   See also `Auto.leftBumpOneShortOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7034-L7066
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7034-L7066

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

theorem Auto.constantLeftBumpOneShortOne {n : ℕ} (hn : 2 ≤ n) :
    C_leftBumpOneShortOne n <
      (185801 / 262144 : ℝ) * (2 : ℝ) ^ 628 := by sorry
