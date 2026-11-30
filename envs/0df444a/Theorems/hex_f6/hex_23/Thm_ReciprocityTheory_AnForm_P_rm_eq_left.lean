-- Prove2me | Theorems.hex_f6.hex_23.Thm_ReciprocityTheory_AnForm_P_rm_eq_left
-- name    : ReciprocityTheory.AnForm.P.rm_eq_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:00:07.40891+00:00
-- url     : https://prove2.me/theorems/f623a565-842a-5573-bdbe-14d529b4af2f
-- title:
--   P: rm eq left
-- statement:
--   The P construction uses the rm eq left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L33-L38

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
open ReciprocityTheory.AnForm.A

theorem ReciprocityTheory.AnForm.P.rm_eq_left {η a b : ℝ} (hη : 0 ≤ η) (h : b + η ≤ a) : regMax η ![a, b] = a := by sorry
