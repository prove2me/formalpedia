-- Prove2me | Theorems.hex_e8.hex_d3.Thm_ReciprocityTheory_AnForm_P_rm_ge_right
-- name    : ReciprocityTheory.AnForm.P.rm_ge_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:00:27.355463+00:00
-- url     : https://prove2.me/theorems/e8d323a0-cd24-4a78-879f-69b5ce4d39f1
-- title:
--   P: rm ge right
-- statement:
--   The P construction uses the rm ge right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L25-L26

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

theorem ReciprocityTheory.AnForm.P.rm_ge_right (η a b : ℝ) : b ≤ regMax η ![a, b] := by sorry
