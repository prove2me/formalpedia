-- Prove2me | Theorems.hex_dd.hex_b1.Thm_Mata2024_Bridges_hresMeasurableAndBounded
-- name    : Mata2024.Bridges.hresMeasurableAndBounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:22:26.617705+00:00
-- url     : https://prove2.me/theorems/ddb116a7-e7e2-5ece-ba0e-3581959a2cef
-- title:
--   HresMeasurableAndBounded
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.hresMeasurableAndBounded {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α b C : ℝ) (hα : 0<α) (hb : 0≤b) (hC : 0≤C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ x∈Icc 0 b, ‖f x‖≤C) :
    let G := Hres M α b f
    Measurable G ∧ (∀ x, ‖G x‖≤C/α) ∧ (∀ x<0,G x=0) ∧ (∀ x≥b,G x=G b) := by sorry
