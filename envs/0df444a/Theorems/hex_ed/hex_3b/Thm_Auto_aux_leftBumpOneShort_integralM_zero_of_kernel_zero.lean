-- Prove2me | Theorems.hex_ed.hex_3b.Thm_Auto_aux_leftBumpOneShort_integralM_zero_of_kernel_zero
-- name    : Auto.aux_leftBumpOneShort_integralM_zero_of_kernel_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:43.688062+00:00
-- url     : https://prove2.me/theorems/ed3bda02-8d3b-5b09-ae07-782d331c5bb1
-- title:
--   Auto: aux left Bump One Short integral M zero of kernel zero
-- statement:
--   The Auto construction uses the aux left Bump One Short integral M zero of kernel zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6565-L6585
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6565-L6585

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

theorem Auto.aux_leftBumpOneShort_integralM_zero_of_kernel_zero
    (c : ℝ) (hc : 0 < c) (psi : SchwartzMap ℝ ℝ)
    (hzero : (fun v : RealPlane => c * integralFctKernel (fun x => psi x)
      (WithLp.toLp 2 ![v.1, v.2])) = 0) (s : ℝ) :
    aux_leftBumpOneShort_integralM s psi = 0 := by sorry
