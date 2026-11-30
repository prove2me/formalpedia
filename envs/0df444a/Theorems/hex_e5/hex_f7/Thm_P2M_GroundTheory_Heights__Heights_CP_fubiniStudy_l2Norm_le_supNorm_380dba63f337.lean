-- Prove2me | Theorems.hex_e5.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_le_supNorm_380dba63f337
-- name    : P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_le_supNorm_380dba63f337
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:28.694234+00:00
-- url     : https://prove2.me/theorems/e5f7654c-05bd-576e-8078-7d3cfa33b97b
-- title:
--   P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm le sup Norm 380dba63f337: P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm le sup Norm 380dba63f337
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm le sup Norm 380dba63f337 construction uses the P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm le sup Norm 380dba63f337 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L208-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L208-L218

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

theorem P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_le_supNorm_380dba63f337 {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n) :
    l2Norm (N := N) n P ≤ supNorm n P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fubiniStudy_l2Norm_le_supNorm» := P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_le_supNorm_380dba63f337
