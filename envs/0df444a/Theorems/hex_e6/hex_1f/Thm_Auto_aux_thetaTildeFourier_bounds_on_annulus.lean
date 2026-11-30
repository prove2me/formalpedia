-- Prove2me | Theorems.hex_e6.hex_1f.Thm_Auto_aux_thetaTildeFourier_bounds_on_annulus
-- name    : Auto.aux_thetaTildeFourier_bounds_on_annulus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:03:43.082119+00:00
-- url     : https://prove2.me/theorems/e61ff832-fb60-5f5f-84ce-390d66ca69a9
-- title:
--   Auto: aux theta Tilde Fourier bounds on annulus
-- statement:
--   The Auto construction uses the aux theta Tilde Fourier bounds on annulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5040-L5171
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5040-L5171

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_thetaTildeFourier_bounds_on_annulus
    (b : windowBasedBumpFunctions) (xi : ℝ) (hxi : xi ∈ aux_frequencyAnnulus) :
    ‖iteratedDeriv 0 (aux_thetaTildeFourier b) xi‖ ≤ 2 * C_uniPair ∧
    ‖iteratedDeriv 1 (aux_thetaTildeFourier b) xi‖ ≤ 19 * C_uniPair ∧
    ‖iteratedDeriv 2 (aux_thetaTildeFourier b) xi‖ ≤ 309 * C_uniPair ∧
    ‖iteratedDeriv 3 (aux_thetaTildeFourier b) xi‖ ≤ 7425 * C_uniPair := by sorry
