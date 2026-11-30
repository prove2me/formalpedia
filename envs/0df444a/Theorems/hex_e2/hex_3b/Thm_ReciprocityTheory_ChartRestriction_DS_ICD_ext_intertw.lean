-- Prove2me | Theorems.hex_e2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ext_intertw
-- name    : ReciprocityTheory.ChartRestriction.DS.ICD.ext_intertw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:23:59.240907+00:00
-- url     : https://prove2.me/theorems/e23ba6bd-b8f3-592a-af55-856f4fdbb36c
-- title:
--   ICD: ext intertw
-- statement:
--   The ICD construction uses the ext intertw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L67-L73

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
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
open ReciprocityTheory.ChartRestriction.DS.ICD
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {C₁ : Submodule ℂ H₁} [C₁.HasOrthogonalProjection] {C₂ : Submodule ℂ H₂}

theorem ReciprocityTheory.ChartRestriction.DS.ICD.ext_intertw {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)}
    {G : Set (Matrix (Fin n) (Fin n) ℂ)} (U : C₁ ≃ₗᵢ[ℂ] C₂)
    (hU : ∀ g ∈ G, ∀ x y : C₁, (x : H₁) = σ₁ g (y : H₁) → ((U x : C₂) : H₂) = σ₂ g ((U y : C₂) : H₂))
    (hst : ∀ g ∈ G, ∀ x ∈ C₁, σ₁ g x ∈ C₁) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ G) {x : H₁} (hx : x ∈ C₁) :
    ext U (σ₁ g x) = σ₂ g (ext U x) := by sorry
