-- Prove2me | Theorems.hex_e1.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedPshData_smoothed_local_1729999991af
-- name    : P2M_GroundTheory_Heights__Heights_Regular_BoundedPshData_smoothed_local_1729999991af
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:55:31.632164+00:00
-- url     : https://prove2.me/theorems/e18d677c-503e-5659-a167-90c9e6fd921a
-- title:
--   P2 M Ground Theory Heights  Heights Regular Bounded Psh Data smoothed local 1729999991af: P2 M Ground Theory Heights  Heights Regular Bounded Psh Data smoothed local 1729999991af
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Bounded Psh Data smoothed local 1729999991af construction uses the P2 M Ground Theory Heights  Heights Regular Bounded Psh Data smoothed local 1729999991af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PBoundedGlue.lean#L73-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PBoundedGlue.lean#L73-L86

import Mathlib
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Theorems.hex_4b.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_smoothed_local_a8630248a862
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open Metric Filter Topology Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (IsPsh Mollifier molli regMax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_add_smul levi_re_analytic)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.BoundedPshData
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X} (B : BoundedPshData A)

theorem P2M_GroundTheory_Heights__Heights_Regular_BoundedPshData_smoothed_local_1729999991af (ρ : Mollifier D) {t : ℝ} (ht : 0 < t) (j : Fin B.N)
    {z : Fin D → ℂ} (hz : closedBall z t ⊆ (B.chart j).target) :
    ContDiffAt ℝ ∞ (B.smoothed ρ t j) z ∧ ∀ w, 0 ≤ levi (B.smoothed ρ t j) z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«BoundedPshData».«smoothed_local» := P2M_GroundTheory_Heights__Heights_Regular_BoundedPshData_smoothed_local_1729999991af
