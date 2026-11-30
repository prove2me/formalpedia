-- Prove2me | Theorems.hex_db.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_exists_unit_cc958a7a83c5
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_exists_unit_cc958a7a83c5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:38.201022+00:00
-- url     : https://prove2.me/theorems/dbb5daa1-2f40-4793-960b-eee41c68cdf0
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Moment exists unit cc958a7a83c5: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Moment exists unit cc958a7a83c5
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Moment exists unit cc958a7a83c5 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Moment exists unit cc958a7a83c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereMoment.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereMoment.lean#L12-L19

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_95.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped InnerProductSpace
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_exists_unit_cc958a7a83c5 (a : E3) :
    ∃ u : E3, ‖u‖ = 1 ∧ ∀ n : E3, ⟪a, n⟫_ℝ = ‖a‖ * ⟪u, n⟫_ℝ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereMoment».«exists_unit» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_exists_unit_cc958a7a83c5
