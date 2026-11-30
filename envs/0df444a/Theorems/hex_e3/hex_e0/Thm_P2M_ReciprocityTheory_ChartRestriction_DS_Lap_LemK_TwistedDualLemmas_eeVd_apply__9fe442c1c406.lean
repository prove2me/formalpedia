-- Prove2me | Theorems.hex_e3.hex_e0.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeVd_apply__9fe442c1c406
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeVd_apply__9fe442c1c406
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:41:44.68422+00:00
-- url     : https://prove2.me/theorems/e3e01056-142c-565f-8f5f-d79e63dcd6a0
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas ee Vd apply  9fe442c1c406: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas ee Vd apply  9fe442c1c4
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas ee Vd apply  9fe442c1c406 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas ee Vd apply  9fe442c1c406 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L31-L33

import Definitions.hex_d4.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CompRevRev
import Definitions.hex_ff.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeVd_apply__9fe442c1c406 (E : Fin n → Fin n → Module.End ℂ M) (f : Fin n → M) (d : Fin n) :
    eeVd E f d = -∑ c, E d c (f c) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TwistedDualLemmas».«eeVd_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeVd_apply__9fe442c1c406
