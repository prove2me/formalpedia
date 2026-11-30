-- Prove2me | Theorems.hex_f8.hex_0a.Thm_GlobalTheory_FibreDensity_contDensityOn_eq_fibre_integral
-- name    : GlobalTheory.FibreDensity.contDensityOn_eq_fibre_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:12:51.471077+00:00
-- url     : https://prove2.me/theorems/f80ae428-bf98-5d1d-b62b-bb77cee5a44f
-- title:
--   Fibre Density: cont Density On eq fibre integral
-- statement:
--   The Fibre Density construction uses the cont Density On eq fibre integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContDensityOnEqFibreIntegral.lean#L69-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContDensityOnEqFibreIntegral.lean#L69-L122

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_6f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContDensityOnEqFibreIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.FibreDensity

theorem GlobalTheory.FibreDensity.contDensityOn_eq_fibre_integral : ∀ (V X : Type) [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure V) (f : V → X) (ν : Measure X) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] (B : Set X) (fib : X → Measure V) (φ : V → ℝ) (g : X → ℂ), Continuous f → IsOpen B → IsFibreFamily μ f id Set.univ ν B fib → Continuous φ → HasCompactSupport φ → (∀ v, 0 ≤ φ v) → IsContDensityOn μ f id ν B (fun v => (φ v : ℂ)) g → ∀ b ∈ B, g b = ((∫ v, φ v ∂(fib b) : ℝ) : ℂ) ∧ ∫⁻ v, ENNReal.ofReal (φ v) ∂(fib b) = ENNReal.ofReal (g b).re := by sorry
