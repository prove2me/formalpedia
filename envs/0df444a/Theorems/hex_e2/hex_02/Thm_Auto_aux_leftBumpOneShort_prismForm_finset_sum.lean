-- Prove2me | Theorems.hex_e2.hex_02.Thm_Auto_aux_leftBumpOneShort_prismForm_finset_sum
-- name    : Auto.aux_leftBumpOneShort_prismForm_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:10:46.495308+00:00
-- url     : https://prove2.me/theorems/e2025bca-17e9-41f9-8225-ead065b77aa1
-- title:
--   Auto: aux left Bump One Short prism Form finset sum
-- statement:
--   The Auto construction uses the aux left Bump One Short prism Form finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6747-L6758
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6747-L6758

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

theorem Auto.aux_leftBumpOneShort_prismForm_finset_sum
    {n J : ℕ} (hn : 1 ≤ n) (M : Fin J → MKernel 1)
    (hM : ∀ j, MemW0 (M j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismForm n 1 (by omega) hn (fun y => ∑ j, M j y) (fun i x => F i x) =
      ∑ j, prismForm n 1 (by omega) hn (M j) (fun i x => F i x) := by sorry
