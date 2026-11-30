-- Prove2me | Theorems.hex_e4.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_det_sub_succAbove
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.det_sub_succAbove
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:31:24.369152+00:00
-- url     : https://prove2.me/theorems/e493e9c0-cf68-57ea-ad3d-fa569887d1f4
-- title:
--   Eval C: det sub succ Above
-- statement:
--   The Eval C construction uses the det sub succ Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L93-L98

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Capelli

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.det_sub_succAbove {m : ℕ} (g g' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (h : g' * g = 1)
    (i j : Fin (m + 1)) :
    (g.submatrix i.succAbove j.succAbove).det = (-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) * (g.det * g' j i) := by sorry
