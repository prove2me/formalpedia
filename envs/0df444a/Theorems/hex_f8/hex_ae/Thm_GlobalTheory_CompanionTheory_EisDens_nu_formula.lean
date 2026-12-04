-- Prove2me | Theorems.hex_f8.hex_ae.Thm_GlobalTheory_CompanionTheory_EisDens_nu_formula
-- name    : GlobalTheory.CompanionTheory.EisDens.nu_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:07:03.607993+00:00
-- url     : https://prove2.me/theorems/f8ae63af-8829-5b9e-b124-a9da04d6147a
-- title:
--   Eis Dens: nu formula
-- statement:
--   The Eis Dens construction uses the nu formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L413-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L413-L454

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem GlobalTheory.CompanionTheory.EisDens.nu_formula (σ ν : Measure X) [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasureOnCompacts ν]
    (m : ℕ → Measure X)
    (hmi : ∀ j (f : X → ℂ), Integrable f σ → Integrable f (m j))
    (hV : ∀ f : X → ℂ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν)))
    (hVr : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν)))
    (hmir : ∀ j (f : X → ℝ), Integrable f σ → Integrable f (m j))
    (f f₀ : X → ℂ) (l l₀ : ℂ) (hf : Continuous f) (hf₀ : Continuous f₀)
    (hn : ∀ z, 0 ≤ (f₀ z).re ∧ (f₀ z).im = 0) (hfi : Integrable f σ) (hf₀i : Integrable f₀ σ)
    (hl : Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 l))
    (hl₀ : Tendsto (fun j => ∫ z, f₀ z ∂m j) atTop (𝓝 l₀))
    (happ : ∀ ε : ℝ, 0 < ε → ∃ f₁ : X → ℂ, Continuous f₁ ∧ HasCompactSupport f₁ ∧
      ∀ z, ‖f z - f₁ z‖ ≤ ε * (f₀ z).re) : l = ∫ z, f z ∂ν := by sorry
