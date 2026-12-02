-- Prove2me | Theorems.hex_ea.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_le_490c7e88cc06
-- name    : P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_le_490c7e88cc06
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:30.146173+00:00
-- url     : https://prove2.me/theorems/eaaedfee-7e8b-5e35-9539-85246223be69
-- title:
--   P2 M Ground Theory Heights  Heights Components Generic Count encard bi Union le 490c7e88cc06: P2 M Ground Theory Heights  Heights Components Generic Count encard bi Union le 490c7e88cc06
-- statement:
--   The P2 M Ground Theory Heights  Heights Components Generic Count encard bi Union le 490c7e88cc06 construction uses the P2 M Ground Theory Heights  Heights Components Generic Count encard bi Union le 490c7e88cc06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PComponentsPairPoly.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PComponentsPairPoly.lean#L31-L38

import Mathlib
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_e8.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PComponentsPairPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Matrix ComplexSets
open GroundTheory.Heights₂.Heights.ComponentsGenericCount

theorem P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_le_490c7e88cc06 {ι α : Type*} (F : Finset ι) (S : ι → Set α) :
    (⋃ i ∈ F, S i).encard ≤ ∑ i ∈ F, (S i).encard := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComponentsGenericCount».«encard_biUnion_le» := P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_le_490c7e88cc06
