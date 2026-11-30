-- Prove2me | Theorems.hex_fd.hex_1d.Thm_Auto_aux_caseOne_scaledBracketBumpReal_product_integrable
-- name    : Auto.aux_caseOne_scaledBracketBumpReal_product_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:22:50.35854+00:00
-- url     : https://prove2.me/theorems/fd1d9791-77d7-5581-802d-d2b71224dfe2
-- title:
--   Auto: aux case One scaled Bracket Bump Real product integrable
-- statement:
--   Integrability of a product of translated real-exponent bracket bumps.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3259-L3295
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3259-L3295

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

theorem Auto.aux_caseOne_scaledBracketBumpReal_product_integrable
    (n₀ n₁ s₀ s₁ x₀ x₁ : ℝ) (hn₀ : 1 < n₀) (hn₁ : 0 ≤ n₁)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    Integrable (fun p : ℝ => scaledBracketBumpReal n₀ s₀ (x₀ - p) *
      scaledBracketBumpReal n₁ s₁ (x₁ - p)) := by sorry
