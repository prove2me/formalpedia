-- Prove2me | Theorems.hex_e1.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_mono
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.NE_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T17:03:10.271167+00:00
-- url     : https://prove2.me/theorems/e148ce3c-4d59-53b1-95fe-bc71232699e5
-- title:
--   Dec Inf: NE mono
-- statement:
--   The Dec Inf construction uses the NE mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L50-L53

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_79.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FormBSelfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.NE_mono (E : Fin n → Fin n → Module.End ℂ D) {j j' : ℕ} (h : j ≤ j') (x : D) :
    NE E j x ≤ NE E j' x := by sorry
