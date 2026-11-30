-- Prove2me | Theorems.hex_ea.hex_cc.Thm_GlobalTheory_taylorPts_coord
-- name    : GlobalTheory.taylorPts_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:21:51.266613+00:00
-- url     : https://prove2.me/theorems/eaccb76c-cb09-4381-89fb-2e80bd04f912
-- title:
--   Global Theory: taylor Pts coord
-- statement:
--   The Global Theory construction uses the taylor Pts coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConstantCoeffDpolyOfAdditiveTaylorPts.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConstantCoeffDpolyOfAdditiveTaylorPts.lean#L117-L118

import Mathlib
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory
variable {m n d d' : ℕ}

theorem GlobalTheory.taylorPts_coord (j : Fin n) (i : Fin d) :
    taylorPts n (fun z : Fin n → Fin d → ℂ => z j i) = X (j, i) := by sorry
