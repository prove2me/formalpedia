-- Prove2me | Theorems.hex_f3.hex_0b.Thm_GlobalTheory_DblBox_integral_setAverage_eq_zero_of_cocompact
-- name    : GlobalTheory.DblBox.integral_setAverage_eq_zero_of_cocompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:13:42.598483+00:00
-- url     : https://prove2.me/theorems/f30b091f-a63d-58bf-aef6-5e0199538229
-- title:
--   Dbl Box: integral set Average eq zero of cocompact
-- statement:
--   The Dbl Box construction uses the integral set Average eq zero of cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainProductHaarLattice.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainProductHaarLattice.lean#L21-L43

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_9b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainProductHaarLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
noncomputable section
open GlobalTheory GlobalTheory.DblBox

theorem GlobalTheory.DblBox.integral_setAverage_eq_zero_of_cocompact : ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Γ : Subgroup G) (Δ : Subgroup H) [Countable Γ] [Countable Δ] (μ : Measure G) (ν : Measure H), μ.IsHaarMeasure → ν.IsHaarMeasure →
    ∀ (𝓕 : Set G) (𝓖 : Set H), IsFundamentalDomain Γ 𝓕 μ → IsFundamentalDomain Δ 𝓖 ν →
    (∃ C : Set G, IsCompact C ∧ ∀ g, ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c) → (∃ C : Set H, IsCompact C ∧ ∀ h, ∃ γ ∈ Δ, ∃ c ∈ C, h = γ * c) →
    ∀ θ : G → H → ℂ, Continuous (fun p : G × H => θ p.1 p.2) → (∀ γ ∈ Γ, ∀ δ ∈ Δ, ∀ g h, θ (γ * g) (δ * h) = θ g h) →
    (∀ h, ∫ g in 𝓕, θ g h ∂μ = 0) → ∫ g in 𝓕, (⨍ h in 𝓖, θ g h ∂ν) ∂μ = 0 := by sorry
