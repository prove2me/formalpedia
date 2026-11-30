-- Prove2me | Theorems.hex_e3.hex_43.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_mul_mem_of_mem_blowUpColon_3bcd7f32b15c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_mul_mem_of_mem_blowUpColon_3bcd7f32b15c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:42.705133+00:00
-- url     : https://prove2.me/theorems/e343830c-0682-5a4d-a092-6b83177aa1fa
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR exists mul mem of mem blow Up Colon 3bcd7f32b15c: P2 M Ground Theory Heights  Heights Numbers DVR exists mul mem of mem blow Up Colon 3bcd7f32b15c
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR exists mul mem of mem blow Up Colon 3bcd7f32b15c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR exists mul mem of mem blow Up Colon 3bcd7f32b15c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFinite.lean#L17-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFinite.lean#L17-L42

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFinite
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
noncomputable section
universe u
variable {L : Type*} [Field L]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_mul_mem_of_mem_blowUpColon_3bcd7f32b15c (A : Subring L) (I : Ideal A) (hI : I ≠ ⊥) {g : L}
    (hg : g ∈ blowUpColon L I) : ∃ d : A, d ≠ 0 ∧ ∃ r : A, algebraMap A L d * g = algebraMap A L r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«exists_mul_mem_of_mem_blowUpColon» := P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_mul_mem_of_mem_blowUpColon_3bcd7f32b15c
