-- Prove2me | Theorems.hex_f7.hex_8c.Thm_PositivityTheory_jumpWindows_UnitChartOperator_exists_mulI_bound
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.exists_mulI_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:30:46.436406+00:00
-- url     : https://prove2.me/theorems/f78c2b6b-f263-5316-a9a0-fe8b6c37db4d
-- title:
--   Unit Chart Operator: exists mul I bound
-- statement:
--   The Unit Chart Operator construction uses the exists mul I bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L102-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L102-L113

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
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem PositivityTheory.jumpWindows.UnitChartOperator.exists_mulI_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ M N : LieI ι a, ‖mulI M N‖ ≤ K * ‖M‖ * ‖N‖ := by sorry
