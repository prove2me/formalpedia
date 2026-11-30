-- Prove2me | Theorems.hex_fc.hex_8c.Thm_Auto_lMultiplierAtScale_tendsto_hMultiplier
-- name    : Auto.lMultiplierAtScale_tendsto_hMultiplier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:34.016121+00:00
-- url     : https://prove2.me/theorems/fc8c0bea-6d71-5c01-9c20-4c5fb4cc4241
-- title:
--   Auto: l Multiplier At Scale tendsto h Multiplier
-- statement:
--   Blueprint label `L:F_t`.
--
--   See also `Auto.lMultiplierAtScale_memDoubleSequence`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L685-L713
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L685-L713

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

theorem Auto.lMultiplierAtScale_tendsto_hMultiplier
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun t : ℝ =>
      eLpNorm (lMultiplierAtScale γ t i j - hMultiplier γ i j) 1 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
