-- Prove2me | Theorems.hex_e0.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_secs_iff__9b1e0b2474f7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_secs_iff__9b1e0b2474f7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:21:31.487499+00:00
-- url     : https://prove2.me/theorems/e0bf4035-0816-5615-951b-6c31ad3173a8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem secs iff  9b1e0b2474f7: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem secs iff  9b1e0b2474f7
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem secs iff  9b1e0b2474f7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem secs iff  9b1e0b2474f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L121-L122

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_secs_iff__9b1e0b2474f7 {F : SubSystem S x Ω} {y : Ω} : y ∈ F.secs ↔ ∀ I, y ∈ F.sub I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«Step».«mem_secs_iff'» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_secs_iff__9b1e0b2474f7
