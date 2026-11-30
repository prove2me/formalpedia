-- Prove2me | Theorems.hex_fe.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_aeval_mem_of_stable_alt
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aeval_mem_of_stable_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:39:19.175369+00:00
-- url     : https://prove2.me/theorems/fe0685fc-c4c3-5e3f-99db-2afce0b5f13e
-- title:
--   Lem K: aeval mem of stable alt
-- statement:
--   The Lem K construction uses the aeval mem of stable alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L94-L99

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X' : Type*} [AddCommGroup X'] [Module ℂ X']

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aeval_mem_of_stable_alt {A : Module.End ℂ X'} {G : Submodule ℂ X'} (hG : ∀ x ∈ G, A x ∈ G) (p : ℂ[X]) :
    ∀ x ∈ G, aeval A p x ∈ G := by sorry
