-- Prove2me | Theorems.hex_f6.hex_44.Thm_Auto_aux_phiJ_theta_deriv_formula
-- name    : Auto.aux_phiJ_theta_deriv_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:58:13.17362+00:00
-- url     : https://prove2.me/theorems/f644e7f2-60b3-53a4-b0ef-95ed514384fe
-- title:
--   Auto: aux phi J theta deriv formula
-- statement:
--   The Auto construction uses the aux phi J theta deriv formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1722-L1748
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1722-L1748

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_phiJ_theta_deriv_formula (phi0 phi1 : SchwartzMap ℝ ℝ)
    (m : ℕ) (xi : ℝ) :
    iteratedDeriv m (aux_phiJ_theta phi0 phi1) xi =
      ((2 : ℝ) ^ (-5 : ℤ)) ^ m •
        iteratedDeriv m (aux_phiJ_profile phi0) ((2 : ℝ) ^ (-5 : ℤ) * xi) -
      ((2 : ℝ) ^ (5 : ℤ)) ^ m •
        iteratedDeriv m (aux_phiJ_profile phi1) ((2 : ℝ) ^ (5 : ℤ) * xi) := by sorry
