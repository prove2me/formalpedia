-- Prove2me | Theorems.hex_f2.hex_f2.Thm_GlobalTheory_UnipotentFibration_setIntegral_eq_zero_of_fibre
-- name    : GlobalTheory.UnipotentFibration.setIntegral_eq_zero_of_fibre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:43:08.174221+00:00
-- url     : https://prove2.me/theorems/f2f28741-93f4-5677-8152-7dbbecd64a8c
-- title:
--   Unipotent Fibration: set Integral eq zero of fibre
-- statement:
--   The Unipotent Fibration construction uses the set Integral eq zero of fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfFibre.lean#L72-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfFibre.lean#L72-L185

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}

theorem GlobalTheory.UnipotentFibration.setIntegral_eq_zero_of_fibre : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] (P N : Subgroup G) [Countable P],
    IsClosed (N : Set G) → ∀ (hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N) (ν : MeasureTheory.Measure N) [ν.IsHaarMeasure],
    (∀ (p : G) (hp : p ∈ P), MeasureTheory.Measure.map (fun n : N => (⟨p * n.1 * p⁻¹, hnorm p hp n.1 n.2⟩ : N)) ν = ν) →
    MeasureTheory.Measure.map (fun n : N => n⁻¹) ν = ν →
    ∀ (𝓕N : Set N), MeasureTheory.IsFundamentalDomain (P.subgroupOf N) 𝓕N ν → ν 𝓕N = 1 →
    ∀ (𝓕P : Set G), MeasureTheory.IsFundamentalDomain P 𝓕P μ →
    ∀ (Φ : G → ℂ), Continuous Φ → (∀ p ∈ P, ∀ x, Φ (p * x) = Φ x) → MeasureTheory.IntegrableOn Φ 𝓕P μ →
    (∀ x, ∫ n in 𝓕N, Φ (n.1 * x) ∂ν = 0) → ∫ x in 𝓕P, Φ x ∂μ = 0 := by sorry
