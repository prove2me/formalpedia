-- Prove2me | Theorems.hex_f2.hex_01.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_continuousAt_of_holoOn
-- name    : ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_holoOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:23:21.263735+00:00
-- url     : https://prove2.me/theorems/f201e898-0a24-46ec-b4a9-79cafac8db9d
-- title:
--   Levi Form Boundary Topology: continuous At of holo On
-- statement:
--   The Levi Form Boundary Topology construction uses the continuous At of holo On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L19-L29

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

theorem ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_holoOn {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g) {y : X} (hy : y ∈ U) :
    ContinuousAt g y := by sorry
