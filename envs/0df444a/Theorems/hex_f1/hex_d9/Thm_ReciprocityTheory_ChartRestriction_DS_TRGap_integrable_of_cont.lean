-- Prove2me | Theorems.hex_f1.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_integrable_of_cont
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.integrable_of_cont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:48:38.060833+00:00
-- url     : https://prove2.me/theorems/f1d9afdd-72e8-5052-8475-e32017384a09
-- title:
--   TRGap: integrable of cont
-- statement:
--   The TRGap construction uses the integrable of cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceIntegralRestrict.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceIntegralRestrict.lean#L15-L17

import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear
import Definitions.hex_7c.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceIntegralRestrict
import Theorems.hex_ae.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKA_integrable_of_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {Kg : Type*} [TopologicalSpace Kg] [CompactSpace Kg] [MeasurableSpace Kg] [BorelSpace Kg]
  {μ : Measure Kg} [IsFiniteMeasure μ]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.integrable_of_cont {F : Type*} [NormedAddCommGroup F] [SecondCountableTopologyEither Kg F]
    {f : Kg → F} (hf : Continuous f) : Integrable f μ := by sorry
