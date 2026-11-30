-- Prove2me | Theorems.hex_f8.hex_76.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_first_8070d2f10e9b
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_first_8070d2f10e9b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:00.551711+00:00
-- url     : https://prove2.me/theorems/f87665fe-692a-55f1-ade9-7c85cc841796
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem sup first 8070d2f10e9b: P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem sup first 8070d2f10e9b
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem sup first 8070d2f10e9b construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem sup first 8070d2f10e9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L78-L86

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal
variable {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_first_8070d2f10e9b (P : Ideal (MRing (dualBlocks T))) (a : T → ℤ) (l t : T) :
    (C (a l) * graphFirst l) * graphSecond t ∈
      graphIdeal P (linForm (stackedDiag a)) ⊔ Ideal.span {C (a t) * graphFirst t} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphHorizontal».«mul_mem_sup_first» := P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_first_8070d2f10e9b
