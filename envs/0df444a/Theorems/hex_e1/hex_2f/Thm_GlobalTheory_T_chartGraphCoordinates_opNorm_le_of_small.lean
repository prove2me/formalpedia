-- Prove2me | Theorems.hex_e1.hex_2f.Thm_GlobalTheory_T_chartGraphCoordinates_opNorm_le_of_small
-- name    : GlobalTheory.T.chartGraphCoordinates_opNorm_le_of_small
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:24:58.351816+00:00
-- url     : https://prove2.me/theorems/e12fa0e1-82d3-5714-a413-21b66c87a797
-- title:
--   T: chart Graph Coordinates op Norm le of small
-- statement:
--   The T construction uses the chart Graph Coordinates op Norm le of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartGraphCoordinatesOpNormLeOfSmallStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartGraphCoordinatesOpNormLeOfSmallStatement.lean#L7-L9

import Mathlib
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGraphCoordinatesOpNormLeOfSmall
import Mathlib
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBottomLeftBlock
import Definitions.hex_ac.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGraphCoordinatesOpNormLeOfSmallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ChartGraph
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chartGraphCoordinates_opNorm_le_of_small : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (z : V (nd X)),
    (r : ℝ) ^ 2 * ‖z‖ ≤ 1 / 100 → X.zN (graphCoord X z) ≤ 1 / 50 := by sorry
