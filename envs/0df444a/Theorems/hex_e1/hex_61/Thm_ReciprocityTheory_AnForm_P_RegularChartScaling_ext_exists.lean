-- Prove2me | Theorems.hex_e1.hex_61.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_ext_exists
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.ext_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:45:02.076628+00:00
-- url     : https://prove2.me/theorems/e161da85-a2a6-5d33-8fe4-af16a6173591
-- title:
--   Regular Chart Scaling: ext exists
-- statement:
--   The Regular Chart Scaling construction uses the ext exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartA.lean#L113-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartA.lean#L113-L204

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.ext_exists (S : Finset (Fin D)) {R : ℝ} (hR : 0 < R) {u : (Fin D → ℂ) → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hc : ContinuousOn u (ball 0 R \ coordDiv S))
    (hp : IsPsh (ball 0 R \ coordDiv S) u) (hub : ∀ x ∈ ball 0 R \ coordDiv S, u x ≤ B)
    (κ : ℝ) :
    ∃ w : (Fin D → ℂ) → ℝ, w = extT S R u κ ∧ IsPsh (ball 0 R) w ∧
      (∀ x ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, w x = max (u x) (-κ)) ∧
      ∀ x ∈ ball (0 : Fin D → ℂ) R, ∀ δ > 0, ∃ y ∈ ball (0 : Fin D → ℂ) R \ coordDiv S,
        dist y x < δ ∧ w x ≤ max (u y) (-κ) + δ := by sorry
