-- Prove2me | Theorems.hex_e6.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_sq_eq_22e2f98c6221
-- name    : P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_sq_eq_22e2f98c6221
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:20:21.614383+00:00
-- url     : https://prove2.me/theorems/e62f3770-7d30-5911-b76f-9592c2cb5de1
-- title:
--   P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm sq eq 22e2f98c6221: P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm sq eq 22e2f98c6221
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm sq eq 22e2f98c6221 construction uses the P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm sq eq 22e2f98c6221 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L205-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L205-L206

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

theorem P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_sq_eq_22e2f98c6221 (n : ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) :
    l2Norm (N := N) n P ^ 2 = sectionL2NormSq n P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fubiniStudy_l2Norm_sq_eq» := P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_sq_eq_22e2f98c6221
