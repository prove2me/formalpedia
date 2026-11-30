-- Prove2me | Theorems.hex_e7.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_PositiveTriangularSet_ms_triPos
-- name    : ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.ms_triPos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:58:37.152261+00:00
-- url     : https://prove2.me/theorems/e714bd3d-e159-57b0-91b3-99b010cfe38a
-- title:
--   Positive Triangular Set: ms tri Pos
-- statement:
--   The Positive Triangular Set construction uses the ms tri Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L53-L53

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet

theorem ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.ms_triPos : MeasurableSet (triPos N) := by sorry
