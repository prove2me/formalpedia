-- Prove2me | Theorems.hex_f0.hex_72.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_u0_occurrence
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_u0_occurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:41:22.384245+00:00
-- url     : https://prove2.me/theorems/f072a53b-5c28-4145-807d-dab457c9ff43
-- title:
--   Scratch Case2 Fourier: scratch case Two u0 occurrence
-- statement:
--   The complete orientation-zero Case-2 occurrence bound.  It retains the
--   inverse-scale factor supplied by the diagonal derivative estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8765-L8838
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8765-L8838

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

theorem Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_u0_occurrence (v₀ v₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      ((t₀⁻¹ + t₁⁻¹) *
        (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) ≤
      9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (t₀⁻¹ + t₁⁻¹) *
        (scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁ +
          scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) v₁ +
          scaledBracketBump 2 lam ((v₀ + v₁) / Real.sqrt 2) *
            scaledBracketBump 2 (max t₀ t₁) ((v₀ - v₁) / Real.sqrt 2)) := by sorry
