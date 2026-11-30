-- Prove2me | Theorems.hex_fa.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcIter_eig
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcIter_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:46:47.459555+00:00
-- url     : https://prove2.me/theorems/fa92aa3d-1bb5-43ad-8553-d81975d5387a
-- title:
--   Lem K: vc Iter eig
-- statement:
--   The Lem K construction uses the vc Iter eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L310-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L310-L316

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcIter_eig (A : Module.End ℂ U) (θ : ℕ → ℂ) (k0 : ℕ) {x : U} {t : ℂ} (hx : A x = t • x) :
    ∀ i, vcIter A θ k0 i x = (∏ i' ∈ range i, (t - θ (k0 + i'))) • x
  := by sorry
