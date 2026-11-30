-- Prove2me | Theorems.hex_fb.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_mem_chartRing_of_mem_idealMod_8a833a6e935a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_mem_chartRing_of_mem_idealMod_8a833a6e935a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:29:34.282132+00:00
-- url     : https://prove2.me/theorems/fbe570a6-3d52-5e3a-b584-5b2215243899
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt mem chart Ring of mem ideal Mod 8a833a6e935a: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt mem chart Ring of
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt mem chart Ring of mem ideal Mod 8a833a6e935a construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt mem chart Ring of mem ideal Mod 8a833a6e935a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L77-L86

import Mathlib
import Definitions.hex_82.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltSt
import Definitions.hex_7e.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltKernelSt
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_63.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltFiniteSt
import Definitions.hex_a5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationExists
import Definitions.hex_32.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSubvarDrop
import Definitions.hex_ff.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_QuotGraded
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_67.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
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
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_mem_chartRing_of_mem_idealMod_8a833a6e935a {J : Ideal (Poly S N)} {I : Chart x} {q : Ω}
    (hq : q ∈ idealMod J I) : q ∈ chartRing S x I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«mem_chartRing_of_mem_idealMod» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_mem_chartRing_of_mem_idealMod_8a833a6e935a
