-- Prove2me | Theorems.hex_f6.hex_9f.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap__Multi_card_zero_fcef7041cf06
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap__Multi_card_zero_fcef7041cf06
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:07:27.724544+00:00
-- url     : https://prove2.me/theorems/f69fe9f5-c0db-5f33-95b1-e8bbe615b9e5
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap  Multi card zero fcef7041cf06: P2 M Reciprocity Theory Chart Restriction DS TRGap  Multi card zero fcef7041cf06
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap  Multi card zero fcef7041cf06 construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap  Multi card zero fcef7041cf06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AlgebraMapInvFf.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AlgebraMapInvFf.lean#L69-L72

import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap__Multi_card_zero_fcef7041cf06 (p : ℕ) (v : Fin p → (Fin n × Fin n → ℂ)) (hp : p = 0) :
    ExteriorAlgebra.ιMulti ℂ p v = 1 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«ιMulti_card_zero» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap__Multi_card_zero_fcef7041cf06
