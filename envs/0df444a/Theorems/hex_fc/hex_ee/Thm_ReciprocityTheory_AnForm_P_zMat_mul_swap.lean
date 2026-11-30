-- Prove2me | Theorems.hex_fc.hex_ee.Thm_ReciprocityTheory_AnForm_P_zMat_mul_swap
-- name    : ReciprocityTheory.AnForm.P.zMat_mul_swap
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:53:30.894969+00:00
-- url     : https://prove2.me/theorems/fcee83d6-8dd1-4fe3-a23a-0a004796840e
-- title:
--   P: z Mat mul swap
-- statement:
--   The P construction uses the z Mat mul swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/HomDensB.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/HomDensB.lean#L50-L54

import Definitions.hex_2a.hex_f3.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensA
import Definitions.hex_17.hex_04.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Polynomial Matrix
noncomputable section

theorem ReciprocityTheory.AnForm.P.zMat_mul_swap (N : ℕ) (z : Pairs N → ℂ) (i j : Fin N) :
    zMat N z i j * zMat N z j i = 0 := by sorry
