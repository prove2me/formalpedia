-- Prove2me | Theorems.hex_e6.hex_9e.Thm_GlobalTheory_HeckeIso_rho_mem_locAlg
-- name    : GlobalTheory.HeckeIso.rho_mem_locAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:54:06.372185+00:00
-- url     : https://prove2.me/theorems/e69e2a59-8311-4a57-9fd8-4efdd8057375
-- title:
--   Hecke Iso: rho mem loc Alg
-- statement:
--   The Hecke Iso construction uses the rho mem loc Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L293-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L293-L295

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

theorem GlobalTheory.HeckeIso.rho_mem_locAlg {A B : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) {x : G} (hx : x ∈ A) :
    ρ x ∈ locAlg ρ A B := by sorry
