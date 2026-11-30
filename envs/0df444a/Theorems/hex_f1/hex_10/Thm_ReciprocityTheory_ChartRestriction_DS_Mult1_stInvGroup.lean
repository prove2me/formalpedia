-- Prove2me | Theorems.hex_f1.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stInvGroup
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.stInvGroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:51:18.654956+00:00
-- url     : https://prove2.me/theorems/f110fc8f-4aeb-5e87-a3f1-e7108eea6af1
-- title:
--   Mult1: st Inv Group
-- statement:
--   The Mult1 construction uses the st Inv Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroup.lean#L12-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroup.lean#L12-L53

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_3f.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupB
import Definitions.hex_91.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.stInvGroup (h : UnitaryGroupStructuralFacts) : StInvGroup := by sorry
