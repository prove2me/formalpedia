-- Prove2me | Theorems.hex_f0.hex_13.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_mulI
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.orb_mulI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:18.345246+00:00
-- url     : https://prove2.me/theorems/f013a6a5-e224-5247-a1e6-e5d9d1bc5c6b
-- title:
--   Unit Chart Operator: orb mul I
-- statement:
--   The Unit Chart Operator construction uses the orb mul I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L195-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L195-L206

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
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X))

theorem PositivityTheory.jumpWindows.UnitChartOperator.orb_mulI (g : GL (Fin a) (ι → ℂ)) (v : X) (M : LieI ι a) :
    orb ρ v (mulI (gI g) M) = ρ g (orb ρ v M) := by sorry
