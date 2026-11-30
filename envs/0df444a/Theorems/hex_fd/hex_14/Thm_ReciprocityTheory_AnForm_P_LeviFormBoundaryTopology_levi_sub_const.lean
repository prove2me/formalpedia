-- Prove2me | Theorems.hex_fd.hex_14.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_levi_sub_const
-- name    : ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.levi_sub_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:44:52.386043+00:00
-- url     : https://prove2.me/theorems/fd1482e9-7312-4e77-9854-6e30cd68de29
-- title:
--   Levi Form Boundary Topology: levi sub const
-- statement:
--   The Levi Form Boundary Topology construction uses the levi sub const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L115-L118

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

theorem ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.levi_sub_const {D : ℕ} (f : (Fin D → ℂ) → ℝ) (a : ℝ) (z w : Fin D → ℂ) :
    levi (fun y => f y - a) z w = levi f z w := by sorry
