-- Prove2me | Theorems.hex_dc.hex_9c.Thm_Auto_aux_fourierReal_standardBumpRescale_sub_integrable
-- name    : Auto.aux_fourierReal_standardBumpRescale_sub_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:35:05.314412+00:00
-- url     : https://prove2.me/theorems/dc9cc2bd-6167-5e22-9870-34f596527ff3
-- title:
--   Auto: aux fourier Real standard Bump Rescale sub integrable
-- statement:
--   The Auto construction uses the aux fourier Real standard Bump Rescale sub integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4271-L4285
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4271-L4285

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

theorem Auto.aux_fourierReal_standardBumpRescale_sub_integrable
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun u => aux_fourierReal
      (fun x => standardBumpRescale s x - standardBumpRescale t x) u) := by sorry
