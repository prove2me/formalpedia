-- Prove2me | Theorems.hex_ff.hex_f9.Thm_ReciprocityTheory_AnForm_P_hessC_base_continuousOn
-- name    : ReciprocityTheory.AnForm.P.hessC_base_continuousOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:24:19.372792+00:00
-- url     : https://prove2.me/theorems/fff9a3dc-d782-47cd-930e-99e20183d1c3
-- title:
--   P: hess C base continuous On
-- statement:
--   The P construction uses the hess C base continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/MixedIntegralInclusionExclusion.lean#L212-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/MixedIntegralInclusionExclusion.lean#L212-L230

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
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

theorem ReciprocityTheory.AnForm.P.hessC_base_continuousOn {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (P : LocPot X) (hP : IsPotential A P) (j : Fin A.n) :
    ContinuousOn (fun y => hessC (fun y' => P.φ ((A.chart j).symm y) ((A.chart j).symm y')) y)
      (A.chart j).target := by sorry
