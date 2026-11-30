-- Prove2me | Theorems.hex_de.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_fderiv_add_and_second_fderiv_add
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.fderiv_add_and_second_fderiv_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:54:15.115132+00:00
-- url     : https://prove2.me/theorems/de9e0260-78ef-5dfa-870e-125056d4db0f
-- title:
--   Giv: fderiv add and second fderiv add
-- statement:
--   The Giv construction uses the fderiv add and second fderiv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalLeviPshRegularization.lean#L37-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalLeviPshRegularization.lean#L37-L55

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_a1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalPshRegularizationLogBoundStatement
import Definitions.hex_58.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBoundStatement
import Definitions.hex_51.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MollifyConvergesC2Rate
import Definitions.hex_77.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularization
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
variable {D : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Giv.fderiv_add_and_second_fderiv_add {W : Set (Fin D → ℂ)} (hW : IsOpen W) {q p : (Fin D → ℂ) → ℝ}
    (hq : ContDiffOn ℝ ∞ q W) (hp : ContDiffOn ℝ ∞ p W) {z : Fin D → ℂ} (hz : z ∈ W) :
    fderiv ℝ (fun x => q x + p x) z = fderiv ℝ q z + fderiv ℝ p z ∧
    fderiv ℝ (fderiv ℝ (fun x => q x + p x)) z =
      fderiv ℝ (fderiv ℝ q) z + fderiv ℝ (fderiv ℝ p) z := by sorry
