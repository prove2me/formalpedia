-- Prove2me | Theorems.hex_df.hex_24.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_of_mem_sup_22b44c07e7d6
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_of_mem_sup_22b44c07e7d6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:25.805043+00:00
-- url     : https://prove2.me/theorems/df24dd43-8e27-511e-a9b3-72414daaaa7d
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem of mem sup 22b44c07e7d6: P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem of mem sup 22b44c07e7d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem of mem sup 22b44c07e7d6 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem of mem sup 22b44c07e7d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L14-L20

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

theorem P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_of_mem_sup_22b44c07e7d6 {A : Type*} [CommRing A] {I : Ideal A} {g s : A} (hsg : s * g ∈ I) :
    ∀ x ∈ I ⊔ Ideal.span {g}, s * x ∈ I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphHorizontal».«mul_mem_of_mem_sup» := P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_of_mem_sup_22b44c07e7d6
