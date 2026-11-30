-- Prove2me | Theorems.hex_e5.hex_59.Thm_P2M_GroundTheory_Heights__Heights_CP_normSq2_chartVec_68666587fbed
-- name    : P2M_GroundTheory_Heights__Heights_CP_normSq2_chartVec_68666587fbed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:53.474844+00:00
-- url     : https://prove2.me/theorems/e5590e80-296e-4654-a054-3c1418fa7a31
-- title:
--   P2 M Ground Theory Heights  Heights CP norm Sq2 chart Vec 68666587fbed: P2 M Ground Theory Heights  Heights CP norm Sq2 chart Vec 68666587fbed
-- statement:
--   The P2 M Ground Theory Heights  Heights CP norm Sq2 chart Vec 68666587fbed construction uses the P2 M Ground Theory Heights  Heights CP norm Sq2 chart Vec 68666587fbed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L49-L52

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

theorem P2M_GroundTheory_Heights__Heights_CP_normSq2_chartVec_68666587fbed (i : Fin (N + 1)) (z : Fin N → ℂ) :
    normSq2 (chartVec i z) = 1 + ∑ j, ‖z j‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«normSq2_chartVec» := P2M_GroundTheory_Heights__Heights_CP_normSq2_chartVec_68666587fbed
