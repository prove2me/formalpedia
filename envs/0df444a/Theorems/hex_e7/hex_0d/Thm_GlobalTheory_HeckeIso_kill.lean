-- Prove2me | Theorems.hex_e7.hex_0d.Thm_GlobalTheory_HeckeIso_kill
-- name    : GlobalTheory.HeckeIso.kill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:18.824928+00:00
-- url     : https://prove2.me/theorems/e70d2ecf-4844-573a-9f0d-5c307846673d
-- title:
--   Hecke Iso: kill
-- statement:
--   The Hecke Iso construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L178-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L178-L195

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

theorem GlobalTheory.HeckeIso.kill {A B : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hd : ∀ g, ∃ x ∈ A, ∃ y ∈ B, g = x * y) {S : Submodule ℂ V} (hS : Irr ρ S) (d : Module.End ℂ V)
    (hdB : ∀ y ∈ B, ∀ s, d (ρ y s) = ρ y (d s)) (T : Submodule ℂ V) (hT : T ≤ S) (hT0 : T ≠ ⊥)
    (hTA : ∀ x ∈ A, ∀ t ∈ T, ρ x t ∈ T) (hdT : ∀ t ∈ T, d t = 0) : ∀ s ∈ S, d s = 0 := by sorry
