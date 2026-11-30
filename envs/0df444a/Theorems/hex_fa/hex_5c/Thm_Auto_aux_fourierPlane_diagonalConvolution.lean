-- Prove2me | Theorems.hex_fa.hex_5c.Thm_Auto_aux_fourierPlane_diagonalConvolution
-- name    : Auto.aux_fourierPlane_diagonalConvolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:11:46.308044+00:00
-- url     : https://prove2.me/theorems/fa5cc2b0-56da-5b8d-8188-5abed4e4eb18
-- title:
--   Auto: aux fourier Plane diagonal Convolution
-- statement:
--   The real-valued specialization of diagonal convolution in product coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L977-L1010
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L977-L1010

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

theorem Auto.aux_fourierPlane_diagonalConvolution
    (F : RealPlane → ℝ) (ρ : ℝ → ℝ) (hF : MemW0 F) (hρ : MemW0 ρ)
    (ξ : RealPlane) :
    aux_fourierPlane (fun v => ∫ p : ℝ, F (v.1 - p, v.2 - p) * ρ p) ξ =
      aux_fourierPlane F ξ * aux_fourierReal ρ (ξ.1 + ξ.2) := by sorry
