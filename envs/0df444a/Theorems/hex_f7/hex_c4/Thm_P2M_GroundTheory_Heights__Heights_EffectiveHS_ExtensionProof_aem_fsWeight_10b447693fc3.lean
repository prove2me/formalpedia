-- Prove2me | Theorems.hex_f7.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_fsWeight_10b447693fc3
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_fsWeight_10b447693fc3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:58.362425+00:00
-- url     : https://prove2.me/theorems/f7c47194-2a01-404f-8f0d-bda28cba119d
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem fs Weight 10b447693fc3: P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem fs Weight 10b447693fc3
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem fs Weight 10b447693fc3 construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem fs Weight 10b447693fc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L92-L97

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
variable {X : EmbDatum D}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_fsWeight_10b447693fc3 {N : ℕ} (A : FinHolAtlas D U) (k : Fin A.n) (e : Fin N → Fin A.n → U → ℂ)
    (he : ∀ i, ContinuousOn (e i k ∘ (A.chart k).symm) (A.chart k).target) :
    AEMeasurable (fun y => fsWeight e k ((A.chart k).symm y)) (volume.restrict (piece A k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«aem_fsWeight» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_fsWeight_10b447693fc3
