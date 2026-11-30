-- Prove2me | Theorems.hex_f8.hex_93.Thm_P2M_GroundTheory_Heights__Heights_CP_mem_tautLine_mk_42a3b1f901dd
-- name    : P2M_GroundTheory_Heights__Heights_CP_mem_tautLine_mk_42a3b1f901dd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:17.744312+00:00
-- url     : https://prove2.me/theorems/f8938bbd-b440-5dc9-89e4-f1a045a7b319
-- title:
--   P2 M Ground Theory Heights  Heights CP mem taut Line mk 42a3b1f901dd: P2 M Ground Theory Heights  Heights CP mem taut Line mk 42a3b1f901dd
-- statement:
--   The P2 M Ground Theory Heights  Heights CP mem taut Line mk 42a3b1f901dd construction uses the P2 M Ground Theory Heights  Heights CP mem taut Line mk 42a3b1f901dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L59-L60

import Mathlib
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_mem_tautLine_mk_42a3b1f901dd (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) : v ∈ tautLine (Projectivization.mk ℂ v hv) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«mem_tautLine_mk» := P2M_GroundTheory_Heights__Heights_CP_mem_tautLine_mk_42a3b1f901dd
