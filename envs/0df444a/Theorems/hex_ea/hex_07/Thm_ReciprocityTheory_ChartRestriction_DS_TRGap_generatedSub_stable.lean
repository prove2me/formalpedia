-- Prove2me | Theorems.hex_ea.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_generatedSub_stable
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.generatedSub_stable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:30:04.254172+00:00
-- url     : https://prove2.me/theorems/ea0744a0-3689-540d-966a-174bbf98cf96
-- title:
--   TRGap: generated Sub stable
-- statement:
--   The TRGap construction uses the generated Sub stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GeneratedSubStable.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GeneratedSubStable.lean#L19-L21

import Definitions.hex_ba.hex_0d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LoweringSpanDiagStable
import Definitions.hex_0a.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Transported
import Definitions.hex_89.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SecondKernelCoupled
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_43.hex_58.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GeneratedSubStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.generatedSub_stable (E : Fin n → Fin n → Module.End ℂ N) (V : Submodule ℂ N) (a b : Fin n) {v : N}
    (hv : v ∈ genSub E V) : E a b v ∈ genSub E V := by sorry
