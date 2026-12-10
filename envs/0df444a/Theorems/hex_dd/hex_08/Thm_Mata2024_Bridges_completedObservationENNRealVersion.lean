-- Prove2me | Theorems.hex_dd.hex_08.Thm_Mata2024_Bridges_completedObservationENNRealVersion
-- name    : Mata2024.Bridges.completedObservationENNRealVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:32:47.046609+00:00
-- url     : https://prove2.me/theorems/dd083698-705a-5fbe-a402-90e88d1b6a17
-- title:
--   Raw measurable version of a nonnegative extended variable
-- statement:
--   Raw measurable version of a nonnegative extended variable. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.completedObservationENNRealVersion {Ω U : Type} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    (P : Measure Ω) (X : Ω → U) (f : Ω → ℝ≥0∞)
    (hf : Measurable[(mU.comap X) ⊔ MeasurableSpace.generateFrom
      {S : Set Ω | ∃ N : Set Ω, MeasurableSet[mΩ] N ∧ P N = 0 ∧ S ⊆ N}] f) :
    ∃ g : U → ℝ≥0∞, Measurable g ∧ f =ᵐ[P] fun ω => g (X ω) := by sorry
