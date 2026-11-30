-- Prove2me | Theorems.hex_eb.hex_d7.Thm_PositivityTheory_jumpWindows_UnitChartOperator_c_decay
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.c_decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:30.062987+00:00
-- url     : https://prove2.me/theorems/ebd786d8-7f74-509d-90c1-67db64de7309
-- title:
--   Unit Chart Operator: c decay
-- statement:
--   The Unit Chart Operator construction uses the c decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L253-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L253-L269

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
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.jumpWindows.UnitChartOperator.c_decay {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : V → E} {g : V → F}
    (hg : ∀ N : ℕ, ∃ C : ℝ, ∀ y, (1 + ‖y‖) ^ N * ‖g y‖ ≤ C) (K : ℝ) (k : ℕ)
    (hle : ∀ y, ‖f y‖ ≤ K * (1 + ‖y‖) ^ k * ‖g y‖) :
    ∀ N : ℕ, ∃ C : ℝ, ∀ y, (1 + ‖y‖) ^ N * ‖f y‖ ≤ C := by sorry
