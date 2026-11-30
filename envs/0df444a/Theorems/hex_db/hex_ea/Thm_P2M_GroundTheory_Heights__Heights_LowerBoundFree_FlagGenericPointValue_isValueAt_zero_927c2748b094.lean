-- Prove2me | Theorems.hex_db.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_zero_927c2748b094
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_zero_927c2748b094
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:07:25.285079+00:00
-- url     : https://prove2.me/theorems/dbea2b44-2314-43d3-a6c0-3ef9976de7cc
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value is Value At zero 927c2748b094: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value is Value At z
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value is Value At zero 927c2748b094 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value is Value At zero 927c2748b094 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L16-L17

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_zero_927c2748b094 (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) : IsValueAt y 0 z 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagGenericPointValue».«isValueAt_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_zero_927c2748b094
