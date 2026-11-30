-- Prove2me | Theorems.hex_ed.hex_61.Thm_Auto_aux_shear_difference_pointwise_tendsto
-- name    : Auto.aux_shear_difference_pointwise_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:23:22.371926+00:00
-- url     : https://prove2.me/theorems/ed617cbc-f1f4-56dc-9d82-f3959bb9db90
-- title:
--   Auto: aux shear difference pointwise tendsto
-- statement:
--   Pointwise small-scale convergence of the outer shear-error integrand.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L495-L518
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L495-L518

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

theorem Auto.aux_shear_difference_pointwise_tendsto
    {f : RealPlane → ℝ} (hf : MemW0 f) (q : ℝ) :
    Tendsto (fun t : ℝ =>
      ∫ v : RealPlane, ‖standardBump q *
        (f (v - q • (t, t)) - f v)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
