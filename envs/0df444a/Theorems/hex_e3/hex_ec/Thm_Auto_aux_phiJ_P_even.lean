-- Prove2me | Theorems.hex_e3.hex_ec.Thm_Auto_aux_phiJ_P_even
-- name    : Auto.aux_phiJ_P_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:53:59.499643+00:00
-- url     : https://prove2.me/theorems/e3ecb625-5443-5540-95c7-a312f1f9e08e
-- title:
--   Auto: aux phi J P even
-- statement:
--   The Auto construction uses the aux phi J P even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2299-L2306
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2299-L2306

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

theorem Auto.aux_phiJ_P_even (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hsym : ∀ u : EuclideanSpace ℝ (Fin 2),
      Psi u = Psi (Auto.aux_swapTwo u)) (xi : ℝ) :
    aux_phiJ_P Psi (-xi) = aux_phiJ_P Psi xi := by sorry
