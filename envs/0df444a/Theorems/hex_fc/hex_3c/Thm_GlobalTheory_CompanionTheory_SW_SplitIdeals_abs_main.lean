-- Prove2me | Theorems.hex_fc.hex_3c.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_abs_main
-- name    : GlobalTheory.CompanionTheory.SW.SplitIdeals.abs_main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:23:18.479495+00:00
-- url     : https://prove2.me/theorems/fc3c005b-8efe-5704-a8ec-3b363eded331
-- title:
--   Split Ideals: abs main
-- statement:
--   The Split Ideals construction uses the abs main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticBasisIntegralOrder.lean#L115-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticBasisIntegralOrder.lean#L115-L187

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SplitIdeals
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.SW.SplitIdeals.abs_main (Rs : Subring K) (τ : A →+* A) (B : Module.Basis (Fin 2) K A) (hB0 : B 0 = 1)
    (e : K) (h2 : (2 : K) ≠ 0) (he : e ≠ 0) (hδ : B 1 * B 1 = algebraMap K A (e ^ 2))
    (hτa : ∀ c, τ (algebraMap K A c) = algebraMap K A c) (hτδ : τ (B 1) = -B 1)
    (heR : e ∈ Rs) (heR' : e⁻¹ ∈ Rs) (h2R : (2 : K)⁻¹ ∈ Rs)
    (ϖ : K) (hϖ0 : ϖ ≠ 0) (hϖR : ϖ ∈ Rs) (hϖ' : ϖ⁻¹ ∉ Rs)
    (hfac : ∀ a ∈ Rs, a ≠ 0 → ∃ (u : K) (n : ℕ), u ∈ Rs ∧ u⁻¹ ∈ Rs ∧ a = u * ϖ ^ n)
    (S : Set A) (hS : ∀ y, y ∈ S ↔ ∀ j, B.repr y j ∈ Rs) :
    ¬ IsField A ∧ ∃ c : ℕ × ℕ → A, (∀ i, IsUnit (c i) ∧ c i ∈ S) ∧
      (∀ i : ℕ × ℕ, algebraMap K A (ϖ ^ (i.1 + i.2)) = τ (c i) * c i) ∧
      (∀ x ∈ S, IsUnit x → ∃ i, ∃ u ∈ S, ∃ u' ∈ S, u * u' = 1 ∧ x = c i * u) ∧
      (∀ i j, ∀ u ∈ S, ∀ u' ∈ S, u * u' = 1 → c i = c j * u → i = j) := by sorry
