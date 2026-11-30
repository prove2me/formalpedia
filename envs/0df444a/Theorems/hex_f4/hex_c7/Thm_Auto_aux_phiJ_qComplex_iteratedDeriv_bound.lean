-- Prove2me | Theorems.hex_f4.hex_c7.Thm_Auto_aux_phiJ_qComplex_iteratedDeriv_bound
-- name    : Auto.aux_phiJ_qComplex_iteratedDeriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:47:48.067404+00:00
-- url     : https://prove2.me/theorems/f4c7c2c0-4320-53ac-9174-d6f44760f997
-- title:
--   Auto: aux phi J q Complex iterated Deriv bound
-- statement:
--   The Auto construction uses the aux phi J q Complex iterated Deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2137-L2148
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2137-L2148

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

theorem Auto.aux_phiJ_qComplex_iteratedDeriv_bound
    (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (C : ℝ) (hbound : ∀ m : ℕ, m < 3 → ∀ x, |iteratedDeriv m q x| ≤ C)
    (m : ℕ) (hm : m < 3) (x : ℝ) :
    ‖iteratedDeriv m (aux_phiJ_qComplex q) x‖ ≤ C := by sorry
