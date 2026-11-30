-- Prove2me | Theorems.hex_ea.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_CP_sectionL2NormSq_nonneg_96f0a73b0349
-- name    : P2M_GroundTheory_Heights__Heights_CP_sectionL2NormSq_nonneg_96f0a73b0349
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:27:48.267918+00:00
-- url     : https://prove2.me/theorems/ea7c01cc-9622-5c0f-b0f0-ff883ccec3d0
-- title:
--   P2 M Ground Theory Heights  Heights CP section L2 Norm Sq nonneg 96f0a73b0349: P2 M Ground Theory Heights  Heights CP section L2 Norm Sq nonneg 96f0a73b0349
-- statement:
--   The P2 M Ground Theory Heights  Heights CP section L2 Norm Sq nonneg 96f0a73b0349 construction uses the P2 M Ground Theory Heights  Heights CP section L2 Norm Sq nonneg 96f0a73b0349 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L202-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L202-L203

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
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
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_sectionL2NormSq_nonneg_96f0a73b0349 (n : ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) : 0 ≤ sectionL2NormSq (N := N) n P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«sectionL2NormSq_nonneg» := P2M_GroundTheory_Heights__Heights_CP_sectionL2NormSq_nonneg_96f0a73b0349
