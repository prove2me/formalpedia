-- Prove2me | Theorems.hex_f4.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_coord
-- name    : ReciprocityTheory.ChartRestriction.DS.pmat_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:00:18.392136+00:00
-- url     : https://prove2.me/theorems/f41a0781-cbe0-5011-aafc-41cef8b3bb75
-- title:
--   DS: pmat coord
-- statement:
--   The DS construction uses the pmat coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L104-L107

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

theorem ReciprocityTheory.ChartRestriction.DS.pmat_coord {ε : Fin n → Bool} (z : PCoord ε → ℂ) (ab : PCoord ε) :
    pmat z ab.1.1 ab.1.2 = z ab := by sorry
