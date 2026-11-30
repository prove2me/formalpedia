-- Prove2me | Theorems.hex_f5.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stInvCC
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.stInvCC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:51:54.348544+00:00
-- url     : https://prove2.me/theorems/f5c84519-e739-5f6d-9792-f936d9ad8843
-- title:
--   Mult1: st Inv CC
-- statement:
--   The Mult1 construction uses the st Inv CC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L389-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L389-L391

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.stInvCC : StInvCC := by sorry
