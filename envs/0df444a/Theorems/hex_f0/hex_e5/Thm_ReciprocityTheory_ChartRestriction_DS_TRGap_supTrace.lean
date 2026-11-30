-- Prove2me | Theorems.hex_f0.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_supTrace
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.supTrace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:51:05.44358+00:00
-- url     : https://prove2.me/theorems/f0e542d0-b83b-52ef-a6a4-2fa7f0f88f02
-- title:
--   TRGap: sup Trace
-- statement:
--   The TRGap construction uses the sup Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SupTrace.lean#L75-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SupTrace.lean#L75-L218

import Definitions.hex_f8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_WKTensFockGenSub
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear
import Definitions.hex_3f.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DetOneSubEqSumMinors
import Definitions.hex_23.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteExteriorPower
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_dd.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SupTrace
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open MeasureTheory

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.supTrace (n : ℕ) : SupTraceStatement n := by sorry
