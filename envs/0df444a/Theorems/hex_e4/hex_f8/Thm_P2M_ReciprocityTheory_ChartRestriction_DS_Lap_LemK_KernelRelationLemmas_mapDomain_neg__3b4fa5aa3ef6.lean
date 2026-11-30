-- Prove2me | Theorems.hex_e4.hex_f8.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_mapDomain_neg__3b4fa5aa3ef6
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_mapDomain_neg__3b4fa5aa3ef6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:07.674827+00:00
-- url     : https://prove2.me/theorems/e4f82a02-0306-5262-8d83-b57997ca6d82
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas map Domain neg  3b4fa5aa3ef6: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas map Domain neg
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas map Domain neg  3b4fa5aa3ef6 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas map Domain neg  3b4fa5aa3ef6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L170-L172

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_mapDomain_neg__3b4fa5aa3ef6 {α β : Type*} (f : α → β) (x : α →₀ ℂ) :
    Finsupp.mapDomain f (-x) = -Finsupp.mapDomain f x := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«KernelRelationLemmas».«mapDomain_neg'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_mapDomain_neg__3b4fa5aa3ef6
