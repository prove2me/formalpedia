-- Prove2me | Theorems.hex_f1.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_iSup_ratio_eq_b7278e42daee
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_iSup_ratio_eq_b7278e42daee
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:45.116049+00:00
-- url     : https://prove2.me/theorems/f1f16b0f-df34-5d93-81b0-07eb01d5f187
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Of Bergman i Sup ratio eq b7278e42daee: P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Of Bergman i Sup ratio eq b7278e42daee
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Of Bergman i Sup ratio eq b7278e42daee construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Of Bergman i Sup ratio eq b7278e42daee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralOfBergman.lean#L197-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralOfBergman.lean#L197-L238

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M
open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralOfBergman
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable {L : HolLineBundle A}
variable [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_iSup_ratio_eq_b7278e42daee {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (ℓ : E →ₗ[ℂ] ℂ) (w : ℝ) (hw : 0 ≤ w) :
    ⨆ s : E, ‖ℓ s‖ ^ 2 * w / ‖s‖ ^ 2 = (∑ a, ‖ℓ (b a)‖ ^ 2) * w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IntegralOfBergman».«iSup_ratio_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_iSup_ratio_eq_b7278e42daee
