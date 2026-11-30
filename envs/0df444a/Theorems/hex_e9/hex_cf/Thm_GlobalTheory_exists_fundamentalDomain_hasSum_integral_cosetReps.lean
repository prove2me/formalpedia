-- Prove2me | Theorems.hex_e9.hex_cf.Thm_GlobalTheory_exists_fundamentalDomain_hasSum_integral_cosetReps
-- name    : GlobalTheory.exists_fundamentalDomain_hasSum_integral_cosetReps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:44:21.205692+00:00
-- url     : https://prove2.me/theorems/e9cfa27c-b789-5a73-9ae3-3f25dd063a9e
-- title:
--   Global Theory: exists fundamental Domain has Sum integral coset Reps
-- statement:
--   The Global Theory construction uses the exists fundamental Domain has Sum integral coset Reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFundamentalDomainHasSumIntegralCosetReps.lean#L7-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFundamentalDomainHasSumIntegralCosetReps.lean#L7-L87

import Mathlib
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainHasSumIntegralCosetReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory

theorem GlobalTheory.exists_fundamentalDomain_hasSum_integral_cosetReps :
    ∀ {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) [μ.IsMulLeftInvariant], (∀ g : G, Measurable (fun x => g * x)) →
    ∀ (Γ Q : Subgroup G), Countable Γ → Q ≤ Γ → ∀ D₀ : Set G, IsFundamentalDomain Γ D₀ μ →
    ∀ {ι : Type} [Countable ι] (m : ι → G), (∀ i, m i ∈ Γ) → (∀ δ ∈ Γ, ∃! i, δ * (m i)⁻¹ ∈ Q) →
    ∃ D₁ : Set G, IsFundamentalDomain Q D₁ μ ∧ ∀ f : G → ℂ, AEStronglyMeasurable f μ →
      (∀ i, IntegrableOn (fun g => ‖f (m i * g)‖) D₀ μ) → Summable (fun i => ∫ g in D₀, ‖f (m i * g)‖ ∂μ) →
      IntegrableOn f D₁ μ ∧ HasSum (fun i => ∫ g in D₀, f (m i * g) ∂μ) (∫ g in D₁, f g ∂μ) := by sorry
