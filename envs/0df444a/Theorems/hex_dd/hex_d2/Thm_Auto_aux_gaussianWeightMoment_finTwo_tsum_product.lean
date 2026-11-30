-- Prove2me | Theorems.hex_dd.hex_d2.Thm_Auto_aux_gaussianWeightMoment_finTwo_tsum_product
-- name    : Auto.aux_gaussianWeightMoment_finTwo_tsum_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:59:44.696338+00:00
-- url     : https://prove2.me/theorems/ddd24f6a-ec2a-59ef-94d3-f73aead8cb12
-- title:
--   Auto: aux gaussian Weight Moment fin Two tsum product
-- statement:
--   The Auto construction uses the aux gaussian Weight Moment fin Two tsum product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5651-L5668
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5651-L5668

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

theorem Auto.aux_gaussianWeightMoment_finTwo_tsum_product {f₀ f₁ : ℕ → ℝ}
    (h₀nonneg : ∀ a, 0 ≤ f₀ a) (h₁nonneg : ∀ a, 0 ≤ f₁ a)
    (h₀ : Summable f₀) (h₁ : Summable f₁) :
    (∑' a : ℕ, f₀ a) * (∑' a : ℕ, f₁ a) =
      ∑' m : Fin 2 → ℕ, f₀ (m 0) * f₁ (m 1) := by sorry
