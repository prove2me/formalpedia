-- Prove2me | Theorems.hex_e6.hex_0f.Thm_Auto_aux_whitney_planeRescale_zero_of_coordinate_upper_support
-- name    : Auto.aux_whitney_planeRescale_zero_of_coordinate_upper_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:18.115142+00:00
-- url     : https://prove2.me/theorems/e60fcd5c-bafe-5b69-8885-1c7765fced50
-- title:
--   Auto: aux whitney plane Rescale zero of coordinate upper support
-- statement:
--   The Auto construction uses the aux whitney plane Rescale zero of coordinate upper support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4429-L4448
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4429-L4448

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

theorem Auto.aux_whitney_planeRescale_zero_of_coordinate_upper_support
    (K : RealPlane → ℝ) (t R : ℝ) (ht : 0 < t)
    (hrescale : ∀ z : EuclideanSpace ℝ (Fin 2),
      aux_planeFourier (aux_planeRescale t K) z = aux_planeFourier K (t • z))
    (hsupp : ∀ u : EuclideanSpace ℝ (Fin 2),
      aux_planeFourier K u ≠ 0 → ∀ q : Fin 2, |u q| ≤ R)
    (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2) (hxi : R * t⁻¹ < |z q|) :
    aux_planeFourier (aux_planeRescale t K) z = 0 := by sorry
