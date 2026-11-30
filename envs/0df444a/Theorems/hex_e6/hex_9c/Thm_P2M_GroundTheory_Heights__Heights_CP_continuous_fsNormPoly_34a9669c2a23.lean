-- Prove2me | Theorems.hex_e6.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_fsNormPoly_34a9669c2a23
-- name    : P2M_GroundTheory_Heights__Heights_CP_continuous_fsNormPoly_34a9669c2a23
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:10:19.262236+00:00
-- url     : https://prove2.me/theorems/e69cc77c-fa9a-5a5e-8624-91cc461e22a5
-- title:
--   P2 M Ground Theory Heights  Heights CP continuous fs Norm Poly 34a9669c2a23: P2 M Ground Theory Heights  Heights CP continuous fs Norm Poly 34a9669c2a23
-- statement:
--   The P2 M Ground Theory Heights  Heights CP continuous fs Norm Poly 34a9669c2a23 construction uses the P2 M Ground Theory Heights  Heights CP continuous fs Norm Poly 34a9669c2a23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L122-L134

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

theorem P2M_GroundTheory_Heights__Heights_CP_continuous_fsNormPoly_34a9669c2a23 {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n) :
    Continuous (fsNormPoly (N := N) n P) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«continuous_fsNormPoly» := P2M_GroundTheory_Heights__Heights_CP_continuous_fsNormPoly_34a9669c2a23
