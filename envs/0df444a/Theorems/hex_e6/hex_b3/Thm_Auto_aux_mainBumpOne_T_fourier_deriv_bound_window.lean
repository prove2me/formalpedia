-- Prove2me | Theorems.hex_e6.hex_b3.Thm_Auto_aux_mainBumpOne_T_fourier_deriv_bound_window
-- name    : Auto.aux_mainBumpOne_T_fourier_deriv_bound_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:47.766336+00:00
-- url     : https://prove2.me/theorems/e6b3bb06-e97d-537b-a108-8a74d0f7772b
-- title:
--   Auto: aux main Bump One T fourier deriv bound window
-- statement:
--   The Auto construction uses the aux main Bump One T fourier deriv bound window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3297-L3344
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3297-L3344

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

theorem Auto.aux_mainBumpOne_T_fourier_deriv_bound_window
    (phi : SchwartzMap ℝ ℝ) (hwin : cnWindow C_uniPair N_uniPair phi)
    (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ))) xi‖ ≤
      3 * C_uniPair := by sorry
