-- Prove2me | Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
-- name    : Auto.aux_standardBumpRescale_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:12:17.131578+00:00
-- url     : https://prove2.me/theorems/f485133a-dc03-5837-a9ad-481088393119
-- title:
--   Auto: aux standard Bump Rescale mem W0
-- statement:
--   Positive rescalings of the standard bump remain in the Wiener space.  This is the
--   input needed for the convolution closure in `lMultiplierAtScale_memDoubleSequence`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L266-L318
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L266-L318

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

theorem Auto.aux_standardBumpRescale_memW0 {t : ℝ} (ht : 0 < t) :
    MemW0 (standardBumpRescale t) := by sorry
