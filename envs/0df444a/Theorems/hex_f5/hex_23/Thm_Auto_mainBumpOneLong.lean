-- Prove2me | Theorems.hex_f5.hex_23.Thm_Auto_mainBumpOneLong
-- name    : Auto.mainBumpOneLong
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:21.011768+00:00
-- url     : https://prove2.me/theorems/f523a7ac-00b9-5d8c-8ef8-5ab7b8d1c0e7
-- title:
--   Auto: main Bump One Long
-- statement:
--   **Lemma.**
--
--   Let $J\ge 1$. Then
--
--   $$
--   \|A_{t}(\phi_0)\|^2_{V_{2,J}(t\in 2^\mathbb{Z}; L^2)}  \le C_{\text{lem:mainbump1\_long}}
--   J^{\alpha(n)},
--   $$
--
--   where $C_{\text{lem:mainbump1\_long}}=2(C_{\text{lem:mainbump1\_long2}} +
--   C_{\text{lem:mainbump1\_long1}})$.
--
--   See also `Auto.mainBumpOneLong`,
--   `Auto.mainBumpOneLongTwo`,
--   `Auto.mainBumpOneLongOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2982-L3089
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2982-L3089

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

theorem Auto.mainBumpOneLong {n : ℕ} (hn : 2 ≤ n)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) :
    aux_dyadicVariationBound (C_mainBumpOneLong n) (fun x ↦ phi0 x) f.1 := by sorry
