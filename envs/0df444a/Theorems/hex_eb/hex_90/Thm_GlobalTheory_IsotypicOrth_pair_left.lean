-- Prove2me | Theorems.hex_eb.hex_90.Thm_GlobalTheory_IsotypicOrth_pair_left
-- name    : GlobalTheory.IsotypicOrth.pair_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:07:24.253193+00:00
-- url     : https://prove2.me/theorems/eb9052f7-10fe-4118-839b-609cd26b5f63
-- title:
--   Isotypic Orth: pair left
-- statement:
--   The Isotypic Orth construction uses the pair left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsComplOrthogonalOfNoCommonIrreducibleTypes.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsComplOrthogonalOfNoCommonIrreducibleTypes.lean#L10-L12

import Mathlib
import Definitions.hex_09.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsComplOrthogonalOfNoCommonIrreducibleTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.IsotypicOrth
variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : K →* K}

theorem GlobalTheory.IsotypicOrth.pair_left (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ k φ ψ, B (ρ k φ) (ρ (σ k) ψ) = B φ ψ)
    (k : K) (x y : V) : B (ρ k x) y = B x (ρ (σ k⁻¹) y) := by sorry
