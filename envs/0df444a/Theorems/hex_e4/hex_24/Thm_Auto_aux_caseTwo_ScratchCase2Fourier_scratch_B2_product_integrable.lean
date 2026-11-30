-- Prove2me | Theorems.hex_e4.hex_24.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_B2_product_integrable
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.scratch_B2_product_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:40:54.210797+00:00
-- url     : https://prove2.me/theorems/e4246bb7-6958-48a3-a65f-4354113879d3
-- title:
--   Scratch Case2 Fourier: scratch B2 product integrable
-- statement:
--   Integrability of a product of two translated quadratic scaled bumps.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8397-L8415
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8397-L8415

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.scratch_B2_product_integrable (x₀ x₁ s₀ s₁ : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    Integrable (fun p : ℝ => scaledBracketBump 2 s₀ (x₀ - p) *
      scaledBracketBump 2 s₁ (x₁ - p)) := by sorry
