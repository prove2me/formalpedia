-- Prove2me | Theorems.hex_fa.hex_6c.Thm_Auto_lMultiplier_eq_nMultiplier_diagonalConvolution_endpoint
-- name    : Auto.lMultiplier_eq_nMultiplier_diagonalConvolution_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:16:15.061158+00:00
-- url     : https://prove2.me/theorems/fa6cbafc-546e-5f6e-8349-4271cbc42e9d
-- title:
--   Auto: l Multiplier eq n Multiplier diagonal Convolution endpoint
-- statement:
--   At the terminal coordinate, `L` is the diagonal convolution of `N` and two sigma factors.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4838-L4878
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4838-L4878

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

theorem Auto.lMultiplier_eq_nMultiplier_diagonalConvolution_endpoint
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (hk : ¬ γ.k < n - 1) :
    lMultiplier γ ι i j = fun v =>
      ∫ p : ℝ, nMultiplier γ hkn ι i j (v.1 - p, v.2 - p) *
        realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j) p := by sorry
