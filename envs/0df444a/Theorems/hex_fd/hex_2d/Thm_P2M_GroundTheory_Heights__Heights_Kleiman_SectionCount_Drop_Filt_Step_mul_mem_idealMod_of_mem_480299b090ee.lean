-- Prove2me | Theorems.hex_fd.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_idealMod_of_mem_480299b090ee
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_idealMod_of_mem_480299b090ee
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:29:21.910502+00:00
-- url     : https://prove2.me/theorems/fd2d576c-5e3f-5426-bd48-5f0d99d4cbd8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mul mem ideal Mod of mem 480299b090ee: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mul mem ideal M
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mul mem ideal Mod of mem 480299b090ee construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mul mem ideal Mod of mem 480299b090ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L96-L104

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_idealMod_of_mem_480299b090ee {J₁ pp : Ideal (Poly S N)} {g : Poly S N} {e : ℕ}
    (hpp : ∀ f, f ∈ pp ↔ f * g ∈ J₁) (hg : g.IsHomogeneous e) {I : Chart x} {i : Fin (N + 1)}
    (hi : i ∈ I.1) {b : Ω} (hb : b ∈ idealMod pp I) :
    aeval x g / x i ^ e * b ∈ idealMod J₁ I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«Step».«mul_mem_idealMod_of_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_idealMod_of_mem_480299b090ee
