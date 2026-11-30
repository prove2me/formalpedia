-- Prove2me | Theorems.hex_dc.hex_be.Thm_GlobalTheory_UnipAvg_tsum_setLIntegral_inv
-- name    : GlobalTheory.UnipAvg.tsum_setLIntegral_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:23.235064+00:00
-- url     : https://prove2.me/theorems/dcbe8054-11af-4ec2-bfb4-27107c9c31dd
-- title:
--   Unip Avg: tsum set LIntegral inv
-- statement:
--   The Unip Avg construction uses the tsum set LIntegral inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L120-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L120-L158

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg
variable {G U : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]

theorem GlobalTheory.UnipAvg.tsum_setLIntegral_inv (ι : U →* G) (hι : Function.Injective ι) (hιm : Measurable ι) (ν : Measure U)
    [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (Γ : Subgroup G) (U₀ : Subgroup U) [Countable U₀] (hle : U₀ ≤ Γ.comap ι) {D : Set U}
    (hD : IsFundamentalDomain U₀ D ν)
    (hconj : ∀ γ ∈ Γ, ∃ c : U → U, MeasurePreserving c ν ν ∧ ∀ u, ι (c u) = γ⁻¹ * ι u * γ)
    (φ : G → ℝ≥0∞) (hφ : Measurable φ) :
    ∑' γ : Γ, ∫⁻ u in D, φ ((ι u)⁻¹ * γ) ∂ν = ∑' γ : Γ, ∫⁻ u in D, φ (γ * ι u) ∂ν := by sorry
