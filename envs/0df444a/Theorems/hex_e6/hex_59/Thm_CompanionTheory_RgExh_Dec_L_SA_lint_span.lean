-- Prove2me | Theorems.hex_e6.hex_59.Thm_CompanionTheory_RgExh_Dec_L_SA_lint_span
-- name    : CompanionTheory.RgExh.Dec.L.SA.lint_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:02:41.499187+00:00
-- url     : https://prove2.me/theorems/e659337a-9aa2-5a87-8f69-85f5def8e6e1
-- title:
--   SA: lint span
-- statement:
--   The SA construction uses the lint span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L116-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L116-L125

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

theorem CompanionTheory.RgExh.Dec.L.SA.lint_span {α : Type*} [MeasurableSpace α] (μ : Measure α) (φ : α → M) (w : α → ℝ≥0∞)
    (hm : ∀ f ∈ Submodule.span ℂ (Set.range G), AEMeasurable (fun a => ‖f (φ a)‖ₑ ^ 2 * w a) μ)
    (hG : ∀ p, ∫⁻ a, ‖G p (φ a)‖ₑ ^ 2 * w a ∂μ < ⊤) :
    ∀ f ∈ Submodule.span ℂ (Set.range G), ∫⁻ a, ‖f (φ a)‖ₑ ^ 2 * w a ∂μ < ⊤ := by sorry
