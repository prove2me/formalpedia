-- Prove2me | Theorems.hex_e3.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_sCoef_gt_one
-- name    : ReciprocityTheory.ChartRestriction.DS.sCoef_gt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:29.015304+00:00
-- url     : https://prove2.me/theorems/e37ef9be-0264-5b45-85fa-2bb9060c12b8
-- title:
--   DS: s Coef gt one
-- statement:
--   The DS construction uses the s Coef gt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L14-L18

import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
import Definitions.hex_24.hex_af.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SCoefGeTwoOfHc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.sCoef_gt_one {lam : Fin n → ℝ} (hlam : StrictAnti lam) {i : ℕ} (hi : i + 1 < n) :
    1 < sCoef lam i := by sorry
