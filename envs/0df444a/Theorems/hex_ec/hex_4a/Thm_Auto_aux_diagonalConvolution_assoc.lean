-- Prove2me | Theorems.hex_ec.hex_4a.Thm_Auto_aux_diagonalConvolution_assoc
-- name    : Auto.aux_diagonalConvolution_assoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:00:20.49761+00:00
-- url     : https://prove2.me/theorems/ec4af512-c2ec-5931-b048-300bba3f91f3
-- title:
--   Auto: aux diagonal Convolution assoc
-- statement:
--   Fubini reassociation for two diagonal convolutions in product-plane coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4670-L4778
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4670-L4778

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

theorem Auto.aux_diagonalConvolution_assoc
    (F : RealPlane → ℝ) (rho sigma : ℝ → ℝ)
    (hF : MemW0 F) (hrho : MemW0 rho) (hsigma : MemW0 sigma) (v : RealPlane) :
    (∫ p : ℝ, (∫ q : ℝ, F (v.1 - p - q, v.2 - p - q) * rho q) * sigma p) =
      ∫ r : ℝ, F (v.1 - r, v.2 - r) * realConvolution rho sigma r := by sorry
