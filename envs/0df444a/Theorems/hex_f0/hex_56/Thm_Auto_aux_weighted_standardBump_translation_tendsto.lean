-- Prove2me | Theorems.hex_f0.hex_56.Thm_Auto_aux_weighted_standardBump_translation_tendsto
-- name    : Auto.aux_weighted_standardBump_translation_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:21.309885+00:00
-- url     : https://prove2.me/theorems/f0562445-33ae-5c4a-af32-1afbc7b50bfa
-- title:
--   Auto: aux weighted standard Bump translation tendsto
-- statement:
--   Dominated convergence for large-scale translated standard-bump cancellation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2045-L2087
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2045-L2087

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

theorem Auto.aux_weighted_standardBump_translation_tendsto
    (g : ℝ → ℝ) (hg : Integrable g) (hg_nonneg : ∀ q : ℝ, 0 ≤ g q) :
    Tendsto (fun t : ℝ => ∫ q : ℝ,
      (∫ z : ℝ, ‖standardBump (z - q / t) - standardBump z‖) * g q)
      atTop (nhds 0) := by sorry
