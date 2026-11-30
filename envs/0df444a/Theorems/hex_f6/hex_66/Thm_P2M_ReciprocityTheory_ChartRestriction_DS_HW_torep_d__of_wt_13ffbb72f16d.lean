-- Prove2me | Theorems.hex_f6.hex_66.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HW_torep_d__of_wt_13ffbb72f16d
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_HW_torep_d__of_wt_13ffbb72f16d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:03:52.043637+00:00
-- url     : https://prove2.me/theorems/f666bc4a-a74c-53c2-934b-bacf67aa241b
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS HW torep d  of wt 13ffbb72f16d: P2 M Reciprocity Theory Chart Restriction DS HW torep d  of wt 13ffbb72f16d
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS HW torep d  of wt 13ffbb72f16d construction uses the P2 M Reciprocity Theory Chart Restriction DS HW torep d  of wt 13ffbb72f16d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/ContinuousTorepK.lean#L329-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/ContinuousTorepK.lean#L329-L387

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_HW_torep_d__of_wt_13ffbb72f16d {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) {μ : Fin n → ℝ} {v : T.V}
    (hv : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (torepSig T) μ v) (a : Fin n) :
    T.dτ (Matrix.single a a 1) v = ((μ a : ℝ) : ℂ) • v := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«HW».«torep_dτ_of_wt» := P2M_ReciprocityTheory_ChartRestriction_DS_HW_torep_d__of_wt_13ffbb72f16d
