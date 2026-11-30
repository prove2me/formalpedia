-- Prove2me | Theorems.hex_dc.hex_51.Thm_GlobalTheory_HeckeIso_graph_of_hecke
-- name    : GlobalTheory.HeckeIso.graph_of_hecke
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:59:17.862565+00:00
-- url     : https://prove2.me/theorems/dc518ace-b716-4d43-8a6e-b79fd8b86df9
-- title:
--   Hecke Iso: graph of hecke
-- statement:
--   The Hecke Iso construction uses the graph of hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L503-L531
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L503-L531

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}
variable {C : Submodule ℂ V} {hC : ∀ h, ∀ x ∈ C, ρ h x ∈ C}

theorem GlobalTheory.HeckeIso.graph_of_hecke {A B K : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hd : ∀ g, ∃ x ∈ A, ∃ y ∈ B, g = x * y) (hK : K ≤ A)
    {S₁ S₂ : Submodule ℂ V} (h₁ : Irr ρ S₁) (h₂ : Irr ρ S₂)
    (horb : ∀ x ∈ S₁ ⊔ S₂, ((fun k => ρ k x) '' (K : Set G)).Finite) {f₁ f₂ : V} (hf₁ : f₁ ∈ S₁) (hf₂ : f₂ ∈ S₂)
    (n₁ : f₁ ≠ 0) (n₂ : f₂ ≠ 0) (k₁ : ∀ k ∈ K, ρ k f₁ = f₁) (k₂ : ∀ k ∈ K, ρ k f₂ = f₂)
    (hχ : ∀ x ∈ A, ∃ (R : Finset G) (c : ℂ), R.Nonempty ∧ (∀ γ ∈ R, ∃ a ∈ K, ∃ b ∈ K, γ = a * x * b) ∧
      ∑ γ ∈ R, ρ γ f₁ = c • f₁ ∧ ∑ γ ∈ R, ρ γ f₂ = c • f₂) : ∃ X, IsGraph ρ A S₁ S₂ X := by sorry
