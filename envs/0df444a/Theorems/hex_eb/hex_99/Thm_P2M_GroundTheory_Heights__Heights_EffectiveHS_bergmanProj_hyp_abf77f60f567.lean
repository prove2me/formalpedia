-- Prove2me | Theorems.hex_eb.hex_99.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_bergmanProj_hyp_abf77f60f567
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_bergmanProj_hyp_abf77f60f567
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:59:47.499937+00:00
-- url     : https://prove2.me/theorems/eb994b91-416d-5f71-ac28-f1427899f1b3
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS bergman Proj hyp abf77f60f567: P2 M Ground Theory Heights  Heights Effective HS bergman Proj hyp abf77f60f567
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS bergman Proj hyp abf77f60f567 construction uses the P2 M Ground Theory Heights  Heights Effective HS bergman Proj hyp abf77f60f567 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExtDelta.lean#L40-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExtDelta.lean#L40-L73

import Mathlib
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
import Definitions.hex_c1.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtTwist
import Definitions.hex_be.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtShell
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCutoff
import Definitions.hex_45.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtBergman
import Definitions.hex_dc.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExtDelta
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
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open ExtInhabitants

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_bergmanProj_hyp_abf77f60f567 :
    (∀ k, ContinuousOn (exEmb.wt 2 k ∘ (exEmb.A.chart k).symm) (exEmb.A.chart k).target) ∧
    (∀ k l, ∀ x ∈ (exEmb.A.chart k).source ∩ (exEmb.A.chart l).source,
      exEmb.wt 2 k x = exEmb.wt 2 l x + Real.log (‖exEmb.L₂.g k l x * exEmb.L.g k l x ^ 2‖ ^ 2)) ∧
    (∀ k, ContinuousOn (exOne k ∘ (exEmb.A.chart k).symm) (exEmb.A.chart k).target) ∧
    (∀ k l, ∀ x ∈ (exEmb.A.chart k).source ∩ (exEmb.A.chart l).source,
      exOne k x = jac exEmb.A k l x * exEmb.L₂.g k l x * exEmb.L.g k l x ^ 2 * exOne l x) ∧
    topNormSq exEmb.A (exEmb.wt 2) exOne < ⊤ ∧ exOne ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«bergmanProj_hyp» := P2M_GroundTheory_Heights__Heights_EffectiveHS_bergmanProj_hyp_abf77f60f567
