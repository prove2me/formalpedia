-- Prove2me | Theorems.hex_f3.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_moment_19f65f0707ad
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_moment_19f65f0707ad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:22.490279+00:00
-- url     : https://prove2.me/theorems/f33bc67c-bd18-5317-97c0-46b41e258ed9
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Moment moment 19f65f0707ad: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Moment moment 19f65f0707ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Moment moment 19f65f0707ad construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Moment moment 19f65f0707ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereMoment.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereMoment.lean#L21-L37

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_moment_19f65f0707ad (h0 : SphereHeightUniform.Statement) (a : E3) (k : ℕ) :
    ∫ n, ⟪a, (n : E3)⟫_ℝ ^ k ∂sphereMeasure =
      ‖a‖ ^ k * (2⁻¹ * ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereMoment».«moment» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_moment_19f65f0707ad
