-- Prove2me | Theorems.hex_e0.hex_36.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_unit_gI
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_unit_gI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:25.640468+00:00
-- url     : https://prove2.me/theorems/e036d854-21ac-53c3-91e5-29e096660f3f
-- title:
--   Unit Chart Operator: e unit g I
-- statement:
--   The Unit Chart Operator construction uses the e unit g I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L456-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L456-L457

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_unit_gI (g : GL (Fin a) (ι → ℂ)) (h : IsUnit (Matrix.of (gI g))) : h.unit = g := by sorry
