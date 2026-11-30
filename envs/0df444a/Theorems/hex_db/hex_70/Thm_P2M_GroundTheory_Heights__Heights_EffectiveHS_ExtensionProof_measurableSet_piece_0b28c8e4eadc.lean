-- Prove2me | Theorems.hex_db.hex_70.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurableSet_piece_0b28c8e4eadc
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurableSet_piece_0b28c8e4eadc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:59.636515+00:00
-- url     : https://prove2.me/theorems/db70196f-68af-53d2-bec2-0475910abcdf
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof measurable Set piece 0b28c8e4eadc: P2 M Ground Theory Heights  Heights Effective HS Extension Proof measurable Set piece 0b28c8e4eadc
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof measurable Set piece 0b28c8e4eadc construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof measurable Set piece 0b28c8e4eadc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L19-L32

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurableSet_piece_0b28c8e4eadc (A : FinHolAtlas D U) (k : Fin A.n) : MeasurableSet (piece A k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«measurableSet_piece» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurableSet_piece_0b28c8e4eadc
