-- Prove2me | Theorems.hex_df.hex_8b.Thm_GlobalTheory_HeckeIso_graph_of_fixed_graph
-- name    : GlobalTheory.HeckeIso.graph_of_fixed_graph
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:59:10.757021+00:00
-- url     : https://prove2.me/theorems/df8b18e7-175f-4f22-9200-7177958e5377
-- title:
--   Hecke Iso: graph of fixed graph
-- statement:
--   The Hecke Iso construction uses the graph of fixed graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L415-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L415-L436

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
variable {ι : Type} (ρ : G →* Module.End ℂ V) (Gv Gc : ι → Subgroup G) (J : Subgroup G)
variable {ρ Gv Gc J}

theorem GlobalTheory.HeckeIso.graph_of_fixed_graph (H : PlaceSys Gv Gc J) (horb : ∀ x, ((fun k => ρ k x) '' (J : Set G)).Finite)
    {S₁ S₂ : Submodule ℂ V} (h₁ : Irr ρ S₁) (h₂ : Irr ρ S₂) (n₁ : fixIn ρ J S₁ ≠ ⊥) (n₂ : fixIn ρ J S₂ ≠ ⊥)
    (X : Submodule ℂ (V × V)) (hX0 : X ≠ ⊥) (hXm : ∀ z ∈ X, z.1 ∈ fixIn ρ J S₁ ∧ z.2 ∈ fixIn ρ J S₂)
    (hX : ∀ v, ∀ c ∈ locAlg ρ (Gv v) (Gc v) ⊓ fixAlg ρ J, ∀ z ∈ X, (c z.1, c z.2) ∈ X)
    (i₁ : ∀ u, ((0 : V), u) ∈ X → u = 0) (i₂ : ∀ u, (u, (0 : V)) ∈ X → u = 0) :
    ∃ W, IsGraph ρ ⊤ S₁ S₂ W := by sorry
