-- Prove2me | Theorems.hex_f7.hex_22.Thm_Auto_nMultiplierRhoComplex_memW0
-- name    : Auto.nMultiplierRhoComplex_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:00.460948+00:00
-- url     : https://prove2.me/theorems/f72292a5-45ef-5a5b-b237-a5435692dcae
-- title:
--   Auto: n Multiplier Rho Complex mem W0
-- statement:
--   The complex four-scale representative is a Wiener function.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3674-L3687
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3674-L3687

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

theorem Auto.nMultiplierRhoComplex_memW0 {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) :
    MemW0 (nMultiplierRhoComplex γ hkn ι i j) := by sorry
