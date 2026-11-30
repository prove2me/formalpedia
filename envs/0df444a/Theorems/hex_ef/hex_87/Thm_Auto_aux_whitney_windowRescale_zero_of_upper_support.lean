-- Prove2me | Theorems.hex_ef.hex_87.Thm_Auto_aux_whitney_windowRescale_zero_of_upper_support
-- name    : Auto.aux_whitney_windowRescale_zero_of_upper_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:10.0702+00:00
-- url     : https://prove2.me/theorems/ef874420-56cd-59de-91c5-842744b6e0a3
-- title:
--   Auto: aux whitney window Rescale zero of upper support
-- statement:
--   The Auto construction uses the aux whitney window Rescale zero of upper support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4409-L4427
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4409-L4427

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitney_windowRescale_zero_of_upper_support
    (phi : SchwartzMap ℝ ℝ) (t R : ℝ) (ht : 0 < t)
    (hrescale : ∀ xi : ℝ,
      FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) xi =
        FourierTransform.fourier (fun x : ℝ => (phi x : ℂ)) (t * xi))
    (hsupp : ∀ u : ℝ,
      FourierTransform.fourier (fun x : ℝ => (phi x : ℂ)) u ≠ 0 → |u| ≤ R)
    (xi : ℝ) (hxi : R * t⁻¹ < |xi|) :
    FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) xi = 0 := by sorry
