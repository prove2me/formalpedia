-- Prove2me | Theorems.hex_e9.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adMat_one
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.adMat_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:43:14.384727+00:00
-- url     : https://prove2.me/theorems/e96c07f4-a644-5087-ad69-99d1df1a1edd
-- title:
--   TRGap: ad Mat one
-- statement:
--   The TRGap construction uses the ad Mat one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L57-L67

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.adMat_one : adMat ε (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by sorry
