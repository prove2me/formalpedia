-- Prove2me | Theorems.hex_ff.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_physBasis_coe
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.physBasis_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:32:57.323496+00:00
-- url     : https://prove2.me/theorems/ffeec6dd-c8f4-5805-a155-79a167d5eaa1
-- title:
--   TRGap: phys Basis coe
-- statement:
--   The TRGap construction uses the phys Basis coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L69-L70

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Definitions.hex_44.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.physBasis_coe (S : LfIdx ε) : (physBasis ε S : Fock n) = fockBasis n S.1 := by sorry
