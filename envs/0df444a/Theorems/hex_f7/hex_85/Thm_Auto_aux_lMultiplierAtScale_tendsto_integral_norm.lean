-- Prove2me | Theorems.hex_f7.hex_85.Thm_Auto_aux_lMultiplierAtScale_tendsto_integral_norm
-- name    : Auto.aux_lMultiplierAtScale_tendsto_integral_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:28:47.859107+00:00
-- url     : https://prove2.me/theorems/f785886b-f247-5a5f-9ac9-8481352f3258
-- title:
--   Auto: aux l Multiplier At Scale tendsto integral norm
-- statement:
--   The ordinary `L¹` small-scale convergence used to prove `L:F_t`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L666-L678
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L666-L678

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

theorem Auto.aux_lMultiplierAtScale_tendsto_integral_norm
    {f : RealPlane → ℝ} (hf : MemW0 f) :
    Tendsto (fun t : ℝ => ∫ v : RealPlane,
      |(∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
