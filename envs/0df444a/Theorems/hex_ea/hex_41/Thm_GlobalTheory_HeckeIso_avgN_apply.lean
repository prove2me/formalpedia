-- Prove2me | Theorems.hex_ea.hex_41.Thm_GlobalTheory_HeckeIso_avgN_apply
-- name    : GlobalTheory.HeckeIso.avgN_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:47:44.071146+00:00
-- url     : https://prove2.me/theorems/ea41569b-e7f7-4111-994a-9ec4a04079b0
-- title:
--   Hecke Iso: avg N apply
-- statement:
--   The Hecke Iso construction uses the avg N apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L14-L16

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

theorem GlobalTheory.HeckeIso.avgN_apply (ρ : G →* Module.End ℂ V) (N : Subgroup G) [Fintype (G ⧸ N)] (x : V) :
    avgN ρ N x = ((Fintype.card (G ⧸ N) : ℂ)⁻¹) • ∑ q : G ⧸ N, ρ q.out x := by sorry
