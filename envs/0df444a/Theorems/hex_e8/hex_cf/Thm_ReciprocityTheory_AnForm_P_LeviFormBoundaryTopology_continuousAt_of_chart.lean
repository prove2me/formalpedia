-- Prove2me | Theorems.hex_e8.hex_cf.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_continuousAt_of_chart
-- name    : ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_chart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:53:59.352397+00:00
-- url     : https://prove2.me/theorems/e8cfeada-a829-41ac-ac8b-4bc8d9236984
-- title:
--   Levi Form Boundary Topology: continuous At of chart
-- statement:
--   The Levi Form Boundary Topology construction uses the continuous At of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L10-L17

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_chart {e : ℕ} {X : Type} [TopologicalSpace X] {E : Type*}
    [TopologicalSpace E] (A : FinHolAtlas e X) (f : X → E) (y : X) (j : Fin A.n)
    (hy : y ∈ (A.chart j).source) (hf : ContinuousAt (f ∘ (A.chart j).symm) (A.chart j y)) :
    ContinuousAt f y := by sorry
