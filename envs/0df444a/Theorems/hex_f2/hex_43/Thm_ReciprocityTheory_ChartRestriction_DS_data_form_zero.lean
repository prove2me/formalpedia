-- Prove2me | Theorems.hex_f2.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_data_form_zero
-- name    : ReciprocityTheory.ChartRestriction.DS.data_form_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:26:06.936205+00:00
-- url     : https://prove2.me/theorems/f243dfc7-73e8-5cad-8d6c-9b7b8915cb82
-- title:
--   DS: data form zero
-- statement:
--   The DS construction uses the data form zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/DataGenSubIrred.lean#L174-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/DataGenSubIrred.lean#L174-L282

import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_24.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsAdm
import Definitions.hex_c4.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchurA
import Definitions.hex_8f.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DataGenSubIrred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] {lam₁ : Fin n → ℝ}
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {D₁ : Submodule ℂ H₁}
  {E₁ : Fin n → Fin n → Module.End ℂ D₁} {V₁ : Submodule ℂ D₁}
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {lam₂ : Fin n → ℝ}
  {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)} {D₂ : Submodule ℂ H₂}
  {E₂ : Fin n → Fin n → Module.End ℂ D₂} {V₂ : Submodule ℂ D₂}

theorem ReciprocityTheory.ChartRestriction.DS.data_form_zero (hgap₁ : StdGap ε lam₁)
    (hσ₁ : IsURepOn (UJset ε) σ₁) (hD₁ : IsDerivedOn ε σ₁ D₁ E₁) (hV₁ : IsKIrrHW ε E₁ (lowK ε lam₁) V₁)
    (hc₁ : ∀ v ∈ V₁, casimir E₁ v = (casVal lam₁ : ℂ) • v)
    (hVK₁ : ∀ k ∈ Kset ε, ∀ v ∈ V₁, ∃ w ∈ V₁, (w : H₁) = σ₁ k v)
    (hgap₂ : StdGap ε lam₂)
    (hσ₂ : IsURepOn (UJset ε) σ₂) (hD₂ : IsDerivedOn ε σ₂ D₂ E₂) (hV₂ : IsKIrrHW ε E₂ (lowK ε lam₂) V₂)
    (hc₂ : ∀ v ∈ V₂, casimir E₂ v = (casVal lam₂ : ℂ) • v)
    (hVK₂ : ∀ k ∈ Kset ε, ∀ v ∈ V₂, ∃ w ∈ V₂, (w : H₂) = σ₂ k v)
    (hne : lam₁ ≠ lam₂) (b : D₁ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ)
    (hbE : ∀ a c, ∀ x ∈ genSub E₁ V₁, ∀ y ∈ genSub E₂ V₂, b (E₁ a c x) y = adjSign ε a c * b x (E₂ c a y))
    (hbK : ∀ k ∈ Kset ε, ∀ x ∈ genSub E₁ V₁, ∀ y ∈ genSub E₂ V₂, ∀ x' ∈ genSub E₁ V₁, ∀ y' ∈ genSub E₂ V₂,
      (x' : H₁) = σ₁ k x → (y' : H₂) = σ₂ k y → b x' y' = b x y) :
    ∀ x ∈ genSub E₁ V₁, ∀ y ∈ genSub E₂ V₂, b x y = 0 := by sorry
