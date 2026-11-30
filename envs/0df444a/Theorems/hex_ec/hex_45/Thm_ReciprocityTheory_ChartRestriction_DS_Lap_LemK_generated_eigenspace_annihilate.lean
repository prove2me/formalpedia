-- Prove2me | Theorems.hex_ec.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_generated_eigenspace_annihilate
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.generated_eigenspace_annihilate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:39:43.382132+00:00
-- url     : https://prove2.me/theorems/ec451af7-6059-52d6-928d-a69cf9592ad5
-- title:
--   Lem K: generated eigenspace annihilate
-- statement:
--   The Lem K construction uses the generated eigenspace annihilate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L165-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L165-L183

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.generated_eigenspace_annihilate {N : Type*} [AddCommGroup N] [Module ℂ N] (EN : Fin n → Fin n → Module.End ℂ N)
    (φ : (Fin n → M) →ₗ[ℂ] N)
    (hφ : ∀ (a b : Fin n) (f : Fin n → M), (∀ c, f c ∈ genSub E V) → φ (tensV E a b f) = EN a b (φ f))
    (T : Module.End ℂ (Fin n → M)) (hT : ∀ a b f, T (tensV E a b f) = tensV E a b (T f))
    (hTG : ∀ f : Fin n → M, (∀ c, f c ∈ genSub E V) → ∀ c, T f c ∈ genSub E V)
    (hz : ∀ u : Fin n → M, (∀ c, u c ∈ V) → φ (T u) = 0) {f : Fin n → M}
    (hf : f ∈ genSub (tensV E) (Submodule.pi Set.univ fun _ => V)) : φ (T f) = 0 := by sorry
