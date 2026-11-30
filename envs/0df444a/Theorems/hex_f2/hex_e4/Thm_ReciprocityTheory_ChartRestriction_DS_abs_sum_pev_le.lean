-- Prove2me | Theorems.hex_f2.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_abs_sum_pev_le
-- name    : ReciprocityTheory.ChartRestriction.DS.abs_sum_pev_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:03:55.780267+00:00
-- url     : https://prove2.me/theorems/f2e4938f-ac61-5d92-8ce7-2a21a4e0195b
-- title:
--   DS: abs sum pev le
-- statement:
--   The DS construction uses the abs sum pev le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L295-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L295-L317

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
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

theorem ReciprocityTheory.ChartRestriction.DS.abs_sum_pev_le {ε : Fin n → Bool} (z : PCoord ε → ℂ) (S : Finset (Fin n)) :
    |∑ s ∈ S, pev z s| ≤ rhoP z / 2 := by sorry
