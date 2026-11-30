-- Prove2me | Theorems.hex_e3.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_mem_1197d4948014
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_mem_1197d4948014
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:27.796218+00:00
-- url     : https://prove2.me/theorems/e355e53a-f784-5b80-a978-157e2572c997
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift mem 1197d4948014: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift mem 1197d4948014
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift mem 1197d4948014 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift mem 1197d4948014 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L43-L47

import Mathlib
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_mem_1197d4948014 {w : ((k : Unit) → PBlk 2 k) → ℂ} (hw : w ≠ 0) :
    lineLift w ∈ mcPts (⊥ : Ideal (MRing (PBlk 2))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«lineLift_mem» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_mem_1197d4948014
