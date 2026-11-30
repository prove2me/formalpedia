-- Prove2me | Theorems.hex_ea.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_lineLift_comp_a9707cde141c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_lineLift_comp_a9707cde141c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:02.617692+00:00
-- url     : https://prove2.me/theorems/eaa7fc63-8fc6-5c3c-8ee9-57e54949998b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff line Lift comp a9707cde141c: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff line Lift comp a9707cde
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff line Lift comp a9707cde141c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff line Lift comp a9707cde141c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L53-L59

import Mathlib
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLaplacianLogGrowth
import Definitions.hex_dd.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology InnerProductSpace Laplacian MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_lineLift_comp_a9707cde141c (L : (Fin (1 + 1) → ℂ) ≃ₗ[ℂ] (((k : Unit) → PBlk 2 k) → ℂ))
    {c : ℂ → Fin (1 + 1) → ℂ} (hc : ContDiff ℂ 2 c) : ContDiff ℝ 2 fun w => lineLift (L (c w)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«contDiff_lineLift_comp» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_lineLift_comp_a9707cde141c
