-- Prove2me | Theorems.hex_e0.hex_82.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_adLW_cons__a1687375ccd4
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_adLW_cons__a1687375ccd4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:16.954795+00:00
-- url     : https://prove2.me/theorems/e082fa82-eb6b-58e4-b929-f01787244e4f
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas ad LW cons  a1687375ccd4: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas ad LW cons  a16873
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas ad LW cons  a1687375ccd4 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas ad LW cons  a1687375ccd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L228-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L228-L230

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_bc.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestWeightLiftLemmas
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
variable (V : Submodule ℂ M)
variable (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (hV : IsKStableSub ε E V)

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_adLW_cons__a1687375ccd4 (a b : Fin n) (p : Fin n × Fin n) (w : List (Fin n × Fin n)) :
    adLW a b (p :: w) = kap (adL a b p) (Finsupp.single w 1) + kap (Finsupp.single p 1) (adLW a b w) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«KernelRelationLemmas».«adLW_cons'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_adLW_cons__a1687375ccd4
