-- Prove2me | Theorems.hex_fe.hex_11.Thm_Auto_aux_lMultiplier_negative_eq
-- name    : Auto.aux_lMultiplier_negative_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:50:55.252822+00:00
-- url     : https://prove2.me/theorems/fe11c54f-17e9-56d7-ab12-5c445c5695b6
-- title:
--   Auto: aux l Multiplier negative eq
-- statement:
--   The Auto construction uses the aux l Multiplier negative eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2469-L2483
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2469-L2483

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_lMultiplier_negative_eq
    {n : ℕ} (γ : GeometricParameters n) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) :
    lMultiplier γ ι i j =
      lMultiplierAtScale γ ((2 : ℝ) ^ ι.1.1 *
        γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j -
        lMultiplierAtScale γ ((2 : ℝ) ^ (ι.1.1 + 1) *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j := by sorry
