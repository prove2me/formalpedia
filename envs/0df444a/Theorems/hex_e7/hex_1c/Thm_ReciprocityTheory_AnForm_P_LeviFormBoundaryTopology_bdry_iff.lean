-- Prove2me | Theorems.hex_e7.hex_1c.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_bdry_iff
-- name    : ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.bdry_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:53:49.616379+00:00
-- url     : https://prove2.me/theorems/e71ce72c-7846-4a7f-8b4f-a81b1fc419c3
-- title:
--   Levi Form Boundary Topology: bdry iff
-- statement:
--   The Levi Form Boundary Topology construction uses the bdry iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L43-L57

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

theorem ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.bdry_iff {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X}
    {s : X → X → ℂ} (hS : IsSection A L s) {x z : X} (hz : z ∈ L.U x) :
    s z z = 0 ↔ s x z = 0 := by sorry
