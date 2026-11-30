-- Prove2me | Theorems.hex_e8.hex_5c.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_primitive_integration_by_parts
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.primitive_integration_by_parts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:34:17.109425+00:00
-- url     : https://prove2.me/theorems/e85c7ddf-37e9-534e-a381-6c6290b34c24
-- title:
--   Scratch Case2 Fourier: primitive integration by parts
-- statement:
--   The Scratch Case2 Fourier construction uses the primitive integration by parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8116-L8143
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8116-L8143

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

theorem Auto.aux_caseTwo.ScratchCase2Fourier.primitive_integration_by_parts (rho g : ℝ → ℝ) (hrho : Continuous rho)
    (hg : ∀ x : ℝ, DifferentiableAt ℝ g x)
    (hprimeg : Integrable (fun x : ℝ => rho x * g x))
    (hprimitiveDeriv : Integrable (fun x : ℝ =>
      (∫ q : ℝ in (0 : ℝ)..x, rho q) * fderiv ℝ g x 1))
    (hprimitive : Integrable (fun x : ℝ => (∫ q : ℝ in (0 : ℝ)..x, rho q) * g x)) :
    (∫ x : ℝ, rho x * g x) =
      -∫ x : ℝ, (∫ q : ℝ in (0 : ℝ)..x, rho q) * fderiv ℝ g x 1 := by sorry
