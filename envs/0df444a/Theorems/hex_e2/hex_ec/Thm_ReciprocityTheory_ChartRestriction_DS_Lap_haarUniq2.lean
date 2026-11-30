-- Prove2me | Theorems.hex_e2.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_haarUniq2
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.haarUniq2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:47:45.714544+00:00
-- url     : https://prove2.me/theorems/e2ecf72e-701b-5ca5-9249-79b7dad4ceaf
-- title:
--   Lap: haar Uniq2
-- statement:
--   The Lap construction uses the haar Uniq2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/HaarUniq.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/HaarUniq.lean#L13-L36

import Definitions.hex_84.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ClosedSubgroupsStatement
import Definitions.hex_fe.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSFA
import Definitions.hex_8b.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarUniq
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
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Mult1

theorem ReciprocityTheory.ChartRestriction.DS.Lap.haarUniq2 : HaarUniq2Statement := by sorry
