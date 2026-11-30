-- Prove2me | Theorems.hex_ee.hex_91.Thm_Auto_aux_nMultiplier_diagonal_cancellation
-- name    : Auto.aux_nMultiplier_diagonal_cancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:51.556619+00:00
-- url     : https://prove2.me/theorems/ee91c535-d799-5fb0-a927-b9ca29e724e9
-- title:
--   Auto: aux n Multiplier diagonal cancellation
-- statement:
--   The preceding cancellation identity specialized to the convolution representative of an N
--   multiplier.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4962-L4970
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4962-L4970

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

theorem Auto.aux_nMultiplier_diagonal_cancellation {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (x y : ℝ) :
    nMultiplier γ hkn ι i j (aux_diagonalShear (x, y)) =
      ∫ q : ℝ, hMultiplier γ i j (x + q, q) *
        (nMultiplierRho γ hkn ι i j (y - q) - nMultiplierRho γ hkn ι i j y) := by sorry
