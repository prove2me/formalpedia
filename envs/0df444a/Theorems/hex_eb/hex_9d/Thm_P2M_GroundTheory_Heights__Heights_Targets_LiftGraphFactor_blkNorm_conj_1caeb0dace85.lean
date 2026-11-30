-- Prove2me | Theorems.hex_eb.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_blkNorm_conj_1caeb0dace85
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_blkNorm_conj_1caeb0dace85
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:51.682787+00:00
-- url     : https://prove2.me/theorems/eb9ddb85-f0b2-4d93-b694-8d8c50c6d17b
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Factor blk Norm conj 1caeb0dace85: P2 M Ground Theory Heights  Heights Targets Lift Graph Factor blk Norm conj 1caeb0dace85
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Factor blk Norm conj 1caeb0dace85 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Factor blk Norm conj 1caeb0dace85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphFactor.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphFactor.lean#L39-L41

import Mathlib
import Definitions.hex_d2.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphFactor
import Definitions.hex_07.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphMetric
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Targets.LiftGraphFactor
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_blkNorm_conj_1caeb0dace85 (w : (Σ k, ι k) → ℂ) (k : K) :
    blkNorm (fun p => (starRingEnd ℂ) (w p)) k = blkNorm w k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphFactor».«blkNorm_conj» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_blkNorm_conj_1caeb0dace85
