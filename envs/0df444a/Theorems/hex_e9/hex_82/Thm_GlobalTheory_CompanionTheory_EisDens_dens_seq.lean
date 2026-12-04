-- Prove2me | Theorems.hex_e9.hex_82.Thm_GlobalTheory_CompanionTheory_EisDens_dens_seq
-- name    : GlobalTheory.CompanionTheory.EisDens.dens_seq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:06:52.472977+00:00
-- url     : https://prove2.me/theorems/e98212f5-636f-5917-8d27-2cd172541d5d
-- title:
--   Eis Dens: dens seq
-- statement:
--   The Eis Dens construction uses the dens seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L239-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L239-L313

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens

theorem GlobalTheory.CompanionTheory.EisDens.dens_seq {X N : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace N]
    (σ : Measure X) (lam : Measure N) [SFinite lam] (k : N → X → ℂ) (Y : Set X)
    (g : ℕ → N → ℂ) (G : ℕ → X → ℝ) (hσ : IsFiniteMeasureOnCompacts σ)
    (hk : Measurable (Function.uncurry k)) (hk1 : ∀ x z, ‖k x z‖ ≤ 1) (hY : IsClosed Y) (hσY : σ Yᶜ = 0)
    (hg : ∀ j, Integrable (g j) lam ∧ (∀ x, ‖g j x‖ ≤ 1) ∧
      ∀ z ∈ Y, 0 ≤ G j z ∧ ∫ x, g j x * k x z ∂lam = G j z)
    (hg1 : ∀ x, Tendsto (g · x) atTop (𝓝 1)) :
    ∃ m : ℕ → Measure X, (∀ j, IsFiniteMeasureOnCompacts (m j)) ∧ (∀ j, m j Yᶜ = 0) ∧
      (∀ j (f : X → ℂ), Integrable f σ → Integrable f (m j)) ∧
      (∀ j (f : X → ℝ), Integrable f σ → Integrable f (m j)) ∧
      (∀ f : X → ℂ, Integrable f σ → Integrable (fun x => ∫ z, f z * k x z ∂σ) lam →
        Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ x, ∫ z, f z * k x z ∂σ ∂lam))) ∧
      ∀ (C : Set X) (ε : ℝ) (j : ℕ), (∀ z ∈ C, z ∈ Y → G j z ≤ ε) → 0 ≤ ε → ∀ f : X → ℝ, Integrable f σ →
        (∀ z, 0 ≤ f z) → (∀ z ∈ Y, z ∉ C → f z = 0) → ∫ z, f z ∂m j ≤ ε * ∫ z, f z ∂σ := by sorry
