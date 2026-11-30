-- Prove2me | Theorems.hex_e2.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_le_log_div
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Compare.le_log_div
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:38:29.024266+00:00
-- url     : https://prove2.me/theorems/e2bcf870-0097-5088-846e-c9a2c1f26b61
-- title:
--   Compare: le log div
-- statement:
--   The Compare construction uses the le log div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L84-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L84-L98

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Compare
open ReciprocityTheory.AnForm.P.RegularChartScaling

theorem GlobalTheory.CompanionTheory.Ar.Giv.Compare.le_log_div {t : ℝ} (ht : 0 < t) (hℓ : Real.exp 1 ≤ Real.log (1 / t)) :
    t ≤ Real.log (Real.log (1 / t)) / Real.log (1 / t) := by sorry
