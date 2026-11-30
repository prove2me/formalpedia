-- Prove2me | Theorems.hex_f3.hex_48.Thm_ReciprocityTheory_AnForm_A_kK_integrable
-- name    : ReciprocityTheory.AnForm.A.kK_integrable
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:01:20.023133+00:00
-- url     : https://prove2.me/theorems/f34847b1-8765-4cb7-9a86-b0666c27e415
-- title:
--   A: k K integrable
-- statement:
--   The A construction uses the k K integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/ContinuousTmaxShift.lean#L143-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/ContinuousTmaxShift.lean#L143-L143

import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology
open scoped ContDiff Interval
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem ReciprocityTheory.AnForm.A.kK_integrable : Integrable (kK : (ι → ℝ) → ℝ) := by sorry
