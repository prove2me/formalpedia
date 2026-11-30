-- Prove2me | Theorems.hex_f4.hex_8b.Thm_CompanionTheory_RgExh_Dec_L_SA_ae_lint_span
-- name    : CompanionTheory.RgExh.Dec.L.SA.ae_lint_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:02:39.867243+00:00
-- url     : https://prove2.me/theorems/f48b2112-e8c5-5fb2-a035-40db91a1496f
-- title:
--   SA: ae lint span
-- statement:
--   The SA construction uses the ae lint span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L127-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L127-L141

import Definitions.hex_00.hex_8d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_Imports
import Definitions.hex_d5.hex_89.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_EnormAddSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.SA
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {M ι : Type*} (G : ι → (M → ℂ))

theorem CompanionTheory.RgExh.Dec.L.SA.ae_lint_span {β α : Type*} [MeasurableSpace β] [MeasurableSpace α] (ν : Measure β) (μ : Measure α)
    (φ : β → α → M) (w : α → ℝ≥0∞)
    (hm : ∀ f ∈ Submodule.span ℂ (Set.range G), ∀ x, AEMeasurable (fun a => ‖f (φ x a)‖ₑ ^ 2 * w a) μ)
    (hG : ∀ p, ∀ᵐ x ∂ν, ∫⁻ a, ‖G p (φ x a)‖ₑ ^ 2 * w a ∂μ < ⊤) :
    ∀ f ∈ Submodule.span ℂ (Set.range G), ∀ᵐ x ∂ν, ∫⁻ a, ‖f (φ x a)‖ₑ ^ 2 * w a ∂μ < ⊤ := by sorry
