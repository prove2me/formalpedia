-- Prove2me | Theorems.hex_f4.hex_22.Thm_Auto_aux_fourierReal_standardBumpRescale
-- name    : Auto.aux_fourierReal_standardBumpRescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:15:57.503375+00:00
-- url     : https://prove2.me/theorems/f4221d75-0331-571d-85c4-dcd4eb844855
-- title:
--   Auto: aux fourier Real standard Bump Rescale
-- statement:
--   The raw Fourier transform of a positively rescaled standard bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1174-L1207
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1174-L1207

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

theorem Auto.aux_fourierReal_standardBumpRescale (t : ℝ) (ht : 0 < t) (u : ℝ) :
    aux_fourierReal (standardBumpRescale t) u =
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) (t * u) := by sorry
