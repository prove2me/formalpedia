-- Prove2me | Theorems.hex_f2.hex_24.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_s__sC_28cb1255ff7f
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_s__sC_28cb1255ff7f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:34:33.513577+00:00
-- url     : https://prove2.me/theorems/f224be65-3503-5681-869a-31257b4423b0
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Cone s  s C 28cb1255ff7f: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Cone s  s C 28cb1255ff7f
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Cone s  s C 28cb1255ff7f construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Cone s  s C 28cb1255ff7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IsKRelationCompactWordAction.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IsKRelationCompactWordAction.lean#L77-L87

import Definitions.hex_ec.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SACommSES
import Definitions.hex_ec.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestKTypeVectorExists
import Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
  {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_s__sC_28cb1255ff7f (EM : Fin n → Fin n → Module.End ℂ MM) (φ : MM) (ℓ : V →ₗ[ℂ] ℂ) (a b : Fin n)
    (x : KS (n := n) V) : sθ V EM φ ℓ (sC V a b x) = Pi.single a (sθ V EM φ ℓ x b) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«Cone».«sθ_sC» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_s__sC_28cb1255ff7f
