-- Prove2me | Theorems.hex_e6.hex_97.Thm_Besicovitch_exists_compact_uniformDensitySet_above
-- name    : Besicovitch.exists_compact_uniformDensitySet_above
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:26.565608+00:00
-- url     : https://prove2.me/theorems/e6970103-7cb5-54a3-97da-faf4d8a0e388
-- title:
--   Besicovitch: exists compact uniform Density Set above
-- statement:
--   An almost-everywhere density bound strictly above `sigma` is uniform at a common higher level
--   on a compact core whose discarded mass is a prescribed fraction of the retained mass.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L222-L258
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L222-L258

module
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
public import Definitions.hex_d8.hex_68.Def_Besicovitch_Measure_UniformDensityCompact
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable [BorelSpace X]
variable [SecondCountableTopology X]
variable [CompleteSpace X]

theorem Besicovitch.exists_compact_uniformDensitySet_above
    {A : Set X} (hA : MeasurableSet A)
    (hA_pos : 0 < μH[1] A) (hA_finite : μH[1] A ≠ ∞) {sigma alpha : ℝ}
    (hsigma : 0 ≤ sigma) (halpha : 0 < alpha)
    (hdensity : ∀ᵐ x ∂μH[1].restrict A,
      ENNReal.ofReal sigma < lowerOneDensity A x) :
    ∃ (gamma : ℝ) (m : ℕ) (F : Set X),
      sigma < gamma ∧ IsCompact F ∧
      F ⊆ uniformDensitySet (μH[1].restrict A) A gamma m ∧
        μH[1] (A \ F) < ENNReal.ofReal alpha * μH[1] F := by sorry
