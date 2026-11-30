-- Prove2me | Theorems.hex_ef.hex_da.Thm_Auto_aux_integrable_tsum_of_nonneg
-- name    : Auto.aux_integrable_tsum_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:03:25.140529+00:00
-- url     : https://prove2.me/theorems/efdabc46-f1a7-54c5-aa1a-c897c9d8ae46
-- title:
--   Auto: aux integrable tsum of nonneg
-- statement:
--   The Auto construction uses the aux integrable tsum of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5968-L5993
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5968-L5993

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

theorem Auto.aux_integrable_tsum_of_nonneg
    {ι α : Type*} [Countable ι] [MeasurableSpace α] {μ : Measure α}
    (f : ι → α → ℝ)
    (hmeas : ∀ k, Measurable (f k))
    (hnonneg : ∀ k x, 0 ≤ f k x)
    (hsum : ∀ x, Summable (fun k => f k x))
    (hint : ∀ k, Integrable (f k) μ)
    (hintsum : Summable (fun k => ∫ x, f k x ∂μ)) :
    Integrable (fun x => ∑' k, f k x) μ := by sorry
