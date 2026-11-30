-- Prove2me | Theorems.hex_f4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_jac_ge_one
-- name    : ReciprocityTheory.ChartRestriction.DS.jac_ge_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:29:02.906774+00:00
-- url     : https://prove2.me/theorems/f4dd42f3-bb14-4674-9fba-f117aced4e3d
-- title:
--   DS: jac ge one
-- statement:
--   The DS construction uses the jac ge one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacobianLeExp.lean#L97-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacobianLeExp.lean#L97-L109

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_47.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacobianLeExp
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

theorem ReciprocityTheory.ChartRestriction.DS.jac_ge_one {ε : Fin n → Bool} (z : PCoord ε → ℂ) : 1 ≤ Jac z := by sorry
