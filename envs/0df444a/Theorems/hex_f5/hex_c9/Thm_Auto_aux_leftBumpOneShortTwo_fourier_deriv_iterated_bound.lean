-- Prove2me | Theorems.hex_f5.hex_c9.Thm_Auto_aux_leftBumpOneShortTwo_fourier_deriv_iterated_bound
-- name    : Auto.aux_leftBumpOneShortTwo_fourier_deriv_iterated_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:16.77983+00:00
-- url     : https://prove2.me/theorems/f5c9f357-2953-5446-bfa8-04975cff8910
-- title:
--   Auto: aux left Bump One Short Two fourier deriv iterated bound
-- statement:
--   The Auto construction uses the aux left Bump One Short Two fourier deriv iterated bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7313-L7339
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7313-L7339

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

theorem Auto.aux_leftBumpOneShortTwo_fourier_deriv_iterated_bound (b : windowBasedBumpFunctions)
    (m : ℕ) (hm : m ≤ 2) (xi : ℝ) :
    ‖iteratedDeriv m (deriv (aux_leftBumpOneShortTwo_fourier b)) xi‖ ≤
      (2 : ℝ) ^ 14 * C_uniPair := by sorry
