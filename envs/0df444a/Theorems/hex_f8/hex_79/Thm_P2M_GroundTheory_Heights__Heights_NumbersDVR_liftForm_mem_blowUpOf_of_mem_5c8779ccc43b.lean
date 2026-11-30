-- Prove2me | Theorems.hex_f8.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_mem_blowUpOf_of_mem_5c8779ccc43b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_mem_blowUpOf_of_mem_5c8779ccc43b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:54:02.103871+00:00
-- url     : https://prove2.me/theorems/f8798f5b-7d77-576a-95a8-a9084d9f41e2
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR lift Form mem blow Up Of of mem 5c8779ccc43b: P2 M Ground Theory Heights  Heights Numbers DVR lift Form mem blow Up Of of mem 5c8779ccc43b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR lift Form mem blow Up Of of mem 5c8779ccc43b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR lift Form mem blow Up Of of mem 5c8779ccc43b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpDivisorPush.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpDivisorPush.lean#L18-L32

import Mathlib
import Definitions.hex_41.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BlowUpPushHypothesesExample
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_42.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpDivisorPush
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
variable {K : Type*} {ι : K → Type} {J : Type} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_mem_blowUpOf_of_mem_5c8779ccc43b (P : Ideal (MRing ι R)) (u : J → MRing ι R) {p : MRing ι R}
    (hp : p ∈ P) : liftForm (J := J) p ∈ blowUpOf P u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«liftForm_mem_blowUpOf_of_mem» := P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_mem_blowUpOf_of_mem_5c8779ccc43b
