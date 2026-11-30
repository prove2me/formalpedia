-- Prove2me | Theorems.hex_dd.hex_27.Thm_GlobalTheory_Up_DivUpPf_logSum_levi_nonneg
-- name    : GlobalTheory.Up.DivUpPf.logSum_levi_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:21:42.211553+00:00
-- url     : https://prove2.me/theorems/dd273672-80bf-58d8-b2b7-66ff80fdaff6
-- title:
--   Div Up Pf: log Sum levi nonneg
-- statement:
--   The Div Up Pf construction uses the log Sum levi nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SmoothWtContDiffOn.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SmoothWtContDiffOn.lean#L24-L37

import Mathlib
import Definitions.hex_68.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SumNormSqWPos
import Definitions.hex_7f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IntegrandAemeasurable
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_b9.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustGPf
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_63.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SmoothWtContDiffOn
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.DivUpPf
noncomputable section

theorem GlobalTheory.Up.DivUpPf.logSum_levi_nonneg {n N : ℕ} {U : Set (V n)} (hU : IsOpen U) {g : Fin N → V n → ℂ}
    (hg : ∀ k, DifferentiableOn ℂ (g k) U) {z : V n} (hz : z ∈ U) (hne : ∃ k, g k z ≠ 0)
    (ξ : Fin n → ℂ) :
    0 ≤ (leviV n (fun y => ((Real.log (∑ k, ‖g k y‖ ^ 2) : ℝ) : ℂ)) z ξ).re := by sorry
