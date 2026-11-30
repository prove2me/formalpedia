-- Prove2me | Theorems.hex_eb.hex_a8.Thm_ReciprocityTheory_AnForm_P_contDiffOn_llwChart
-- name    : ReciprocityTheory.AnForm.P.contDiffOn_llwChart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:41:54.081846+00:00
-- url     : https://prove2.me/theorems/eba8d696-9383-5162-b919-ff3d47e138ee
-- title:
--   P: cont Diff On llw Chart
-- statement:
--   The P construction uses the cont Diff On llw Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L78-L82

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.P.contDiffOn_llwChart (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => -Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)))
      {w : Fin 1 → ℂ | j = 1 → w 0 ≠ 0} := by sorry
