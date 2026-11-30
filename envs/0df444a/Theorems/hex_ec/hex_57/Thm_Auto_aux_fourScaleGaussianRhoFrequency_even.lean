-- Prove2me | Theorems.hex_ec.hex_57.Thm_Auto_aux_fourScaleGaussianRhoFrequency_even
-- name    : Auto.aux_fourScaleGaussianRhoFrequency_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:04:56.712035+00:00
-- url     : https://prove2.me/theorems/ec5714ac-ae14-56e3-b342-c3a2c3373139
-- title:
--   Auto: aux four Scale Gaussian Rho Frequency even
-- statement:
--   The Auto construction uses the aux four Scale Gaussian Rho Frequency even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3708-L3725
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3708-L3725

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

theorem Auto.aux_fourScaleGaussianRhoFrequency_even
    (muMinus muPlus lambdaMinus lambdaPlus nu xi : ℝ) :
    fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus nu (-xi) =
      fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus nu xi := by sorry
