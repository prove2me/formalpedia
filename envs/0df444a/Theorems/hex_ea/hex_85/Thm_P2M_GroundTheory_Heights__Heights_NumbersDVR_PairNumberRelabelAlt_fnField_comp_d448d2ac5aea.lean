-- Prove2me | Theorems.hex_ea.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_fnField_comp_d448d2ac5aea
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_fnField_comp_d448d2ac5aea
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:24.169165+00:00
-- url     : https://prove2.me/theorems/ea85f550-cddc-4645-99c5-ec0fc2080afe
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt fn Field comp d448d2ac5aea: P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt fn Field comp d448d2ac5aea
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt fn Field comp d448d2ac5aea construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt fn Field comp d448d2ac5aea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPairNumRelabel.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPairNumRelabel.lean#L36-L52

import Mathlib
import Definitions.hex_4f.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_JoinCoordCompMidSwapVars
import Definitions.hex_5c.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsVerticalComponentFibre
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
import Definitions.hex_00.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosurePullback
import Definitions.hex_aa.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPointNumbers
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_41.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPairNumRelabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IFamily IsFieldIntersection)
open GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabelAlt

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_fnField_comp_d448d2ac5aea {K₁ K₂ : Type} {ι₁ : K₁ → Type} {ι₂ : K₂ → Type} (O : Type) [CommRing O] {Ω : Type}
    [Field Ω] [Algebra O Ω] (e : K₁ ≃ K₂) (σ : (Σ k, ι₁ k) ≃ (Σ k, ι₂ k)) (hσ : ∀ v, (σ v).1 = e v.1)
    (y : (Σ k, ι₂ k) → Ω) :
    IndefiniteRowSideFullHecke.NumbersDVR.Bundles.fnField O y = IndefiniteRowSideFullHecke.NumbersDVR.Bundles.fnField O (y ∘ σ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PairNumberRelabelAlt».«fnField_comp» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_fnField_comp_d448d2ac5aea
