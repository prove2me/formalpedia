-- Prove2me | Theorems.hex_e9.hex_94.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNorm_sq_chartInv_27c04432eb1f
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsNorm_sq_chartInv_27c04432eb1f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:54.522795+00:00
-- url     : https://prove2.me/theorems/e994db2d-9b50-450a-8b6b-0c887fb1e516
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Norm sq chart Inv 27c04432eb1f: P2 M Ground Theory Heights  Heights CP fs Norm sq chart Inv 27c04432eb1f
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Norm sq chart Inv 27c04432eb1f construction uses the P2 M Ground Theory Heights  Heights CP fs Norm sq chart Inv 27c04432eb1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L116-L118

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsNorm_sq_chartInv_27c04432eb1f (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) (i : Fin (N + 1)) (z : Fin N → ℂ) :
    fsNorm (chartInv i z) (restrictForm ℓ _) ^ 2 = ‖ℓ (chartVec i z)‖ ^ 2 / (1 + ∑ j, ‖z j‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsNorm_sq_chartInv» := P2M_GroundTheory_Heights__Heights_CP_fsNorm_sq_chartInv_27c04432eb1f
