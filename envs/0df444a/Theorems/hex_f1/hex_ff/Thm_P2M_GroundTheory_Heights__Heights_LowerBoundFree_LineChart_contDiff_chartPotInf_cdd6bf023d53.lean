-- Prove2me | Theorems.hex_f1.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_chartPotInf_cdd6bf023d53
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_chartPotInf_cdd6bf023d53
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:41:22.52313+00:00
-- url     : https://prove2.me/theorems/f1ff2c04-dfb5-5323-9987-596733bbe120
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff chart Pot Inf cdd6bf023d53: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff chart Pot Inf cdd6bf023d
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff chart Pot Inf cdd6bf023d53 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff chart Pot Inf cdd6bf023d53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L77-L80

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_chartPotInf_cdd6bf023d53 {A : HermLine (PBlk 2)} (hA : IsSmoothHerm A)
    (L : (Fin (1 + 1) → ℂ) ≃ₗ[ℂ] (((k : Unit) → PBlk 2 k) → ℂ)) : ContDiff ℝ 2 (chartPotInf A L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«contDiff_chartPotInf» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_chartPotInf_cdd6bf023d53
