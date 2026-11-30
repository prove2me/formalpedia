-- Prove2me | Theorems.hex_f1.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_gaussA_cint
-- name    : ReciprocityTheory.ChartRestriction.DS.gaussA_cint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:03:56.51223+00:00
-- url     : https://prove2.me/theorems/f1269394-96b5-573f-97c5-21bdab1f8ac3
-- title:
--   DS: gauss A cint
-- statement:
--   The DS construction uses the gauss A cint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/GaussA.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/GaussA.lean#L29-L32

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_aa.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_GaussA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.gaussA_cint : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) := by sorry
