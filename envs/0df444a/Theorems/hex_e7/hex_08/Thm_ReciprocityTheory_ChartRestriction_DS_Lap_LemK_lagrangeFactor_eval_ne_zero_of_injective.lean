-- Prove2me | Theorems.hex_e7.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lagrangeFactor_eval_ne_zero_of_injective
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lagrangeFactor_eval_ne_zero_of_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:40:55.781938+00:00
-- url     : https://prove2.me/theorems/e7080ff3-8641-5e6d-9ffe-00fc2105e6d6
-- title:
--   Lem K: lagrange Factor eval ne zero of injective
-- statement:
--   The Lem K construction uses the lagrange Factor eval ne zero of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L144-L150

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
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {V : Submodule ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lagrangeFactor_eval_ne_zero_of_injective {θ : Fin n → ℝ} (hθ : Function.Injective θ) (s : Fin n) :
    (k3bP θ s).eval ((θ s : ℝ) : ℂ) ≠ 0 := by sorry
