-- Prove2me | Theorems.hex_e0.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiniteBirationalLength_length_quot_maximal_eq_inertiaDeg_25d10f246ff4
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FiniteBirationalLength_length_quot_maximal_eq_inertiaDeg_25d10f246ff4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:28:24.65978+00:00
-- url     : https://prove2.me/theorems/e09f3cb6-6474-5909-aadb-64ef84e24662
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Finite Birational Length length quot maximal eq inertia Deg 25d10f246ff4: P2 M Ground Theory Heights  Heights Numbers DVR Finite Birational Length lengt
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Finite Birational Length length quot maximal eq inertia Deg 25d10f246ff4 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Finite Birational Length length quot maximal eq inertia Deg 25d10f246ff4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFiniteBirationalLength.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFiniteBirationalLength.lean#L18-L29

import Mathlib
import Definitions.hex_09.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreDegreeCut
import Definitions.hex_d8.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PFiniteAlgebraLengthSum
import Definitions.hex_c1.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PLengthDecomp
import Definitions.hex_b6.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KrullDimQuotientEqOneIffEqBot
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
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
open Module IsLocalRing
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.FiniteBirationalLength

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FiniteBirationalLength_length_quot_maximal_eq_inertiaDeg_25d10f246ff4 {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] (𝔫 : Ideal B) [𝔫.IsMaximal] :
    Module.length A (B ⧸ 𝔫) = (𝔫.inertiaDeg A : ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FiniteBirationalLength».«length_quot_maximal_eq_inertiaDeg» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FiniteBirationalLength_length_quot_maximal_eq_inertiaDeg_25d10f246ff4
