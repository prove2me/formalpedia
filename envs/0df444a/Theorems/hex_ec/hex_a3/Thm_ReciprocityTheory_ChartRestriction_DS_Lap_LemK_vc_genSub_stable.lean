-- Prove2me | Theorems.hex_ec.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_genSub_stable
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vc_genSub_stable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:47:33.588706+00:00
-- url     : https://prove2.me/theorems/eca3e42b-d3a5-524c-835e-aa447245954d
-- title:
--   Lem K: vc gen Sub stable
-- statement:
--   The Lem K construction uses the vc gen Sub stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L20-L25

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_f4.hex_7f.Def_Lemmata_SmulListSum_SmulListSum
import Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vc_genSub_stable (T : Fin n → Fin n → Module.End ℂ U) (S : Submodule ℂ U) (a b : Fin n) {v : U}
    (hv : v ∈ genSub T S) : T a b v ∈ genSub T S := by sorry
