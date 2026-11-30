-- Prove2me | Theorems.hex_e6.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_proof_c77eb49f4a08
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_proof_c77eb49f4a08
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:41.989365+00:00
-- url     : https://prove2.me/theorems/e60c92cb-788e-5174-b830-d53ef55487bf
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value proof c77eb49f4a08: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value proof c77eb49f4a08
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value proof c77eb49f4a08 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value proof c77eb49f4a08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L87-L92

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
variable {σ : Type}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_proof_c77eb49f4a08 : FlagGenericPointValue.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagGenericPointValue».«proof» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_proof_c77eb49f4a08
