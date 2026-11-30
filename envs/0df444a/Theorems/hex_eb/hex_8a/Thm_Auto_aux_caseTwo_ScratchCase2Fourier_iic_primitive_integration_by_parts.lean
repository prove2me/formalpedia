-- Prove2me | Theorems.hex_eb.hex_8a.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_iic_primitive_integration_by_parts
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.iic_primitive_integration_by_parts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:35:21.161223+00:00
-- url     : https://prove2.me/theorems/eb8aad59-2634-561f-9a1d-136e2b2f592e
-- title:
--   Scratch Case2 Fourier: iic primitive integration by parts
-- statement:
--   The Scratch Case2 Fourier construction uses the iic primitive integration by parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8180-L8223
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8180-L8223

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

theorem Auto.aux_caseTwo.ScratchCase2Fourier.iic_primitive_integration_by_parts (rho g : ℝ → ℝ) (hrho : Continuous rho)
    (hrhoInt : Integrable rho) (hg : ∀ x : ℝ, DifferentiableAt ℝ g x)
    (hprimeg : Integrable (fun x : ℝ => rho x * g x))
    (hprimitiveDeriv : Integrable (fun x : ℝ =>
      (∫ q : ℝ in Set.Iic x, rho q) * fderiv ℝ g x 1))
    (hprimitive : Integrable (fun x : ℝ => (∫ q : ℝ in Set.Iic x, rho q) * g x)) :
    (∫ x : ℝ, rho x * g x) =
      -∫ x : ℝ, (∫ q : ℝ in Set.Iic x, rho q) * fderiv ℝ g x 1 := by sorry
