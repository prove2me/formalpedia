-- Prove2me | Theorems.hex_e6.hex_0a.Thm_Auto_aux_phiJ_P_eq_ofReal
-- name    : Auto.aux_phiJ_P_eq_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:03:20.18633+00:00
-- url     : https://prove2.me/theorems/e60adc85-8319-5332-a641-7fc2daa1c729
-- title:
--   Auto: aux phi J P eq of Real
-- statement:
--   The Auto construction uses the aux phi J P eq of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2239-L2253
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2239-L2253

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

theorem Auto.aux_phiJ_P_eq_ofReal (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hsym : ∀ u : EuclideanSpace ℝ (Fin 2),
      Psi u = Psi (Auto.aux_swapTwo u)) :
    aux_phiJ_P Psi = fun xi => (aux_phiJ_p Psi xi : ℂ) := by sorry
