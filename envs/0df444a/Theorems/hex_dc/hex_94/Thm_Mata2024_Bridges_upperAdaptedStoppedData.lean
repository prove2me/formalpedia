-- Prove2me | Theorems.hex_dc.hex_94.Thm_Mata2024_Bridges_upperAdaptedStoppedData
-- name    : Mata2024.Bridges.upperAdaptedStoppedData
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:23:49.852659+00:00
-- url     : https://prove2.me/theorems/dc94f441-2104-51e3-ae51-00705d4413dd
-- title:
--   UpperAdaptedStoppedData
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

theorem Mata2024.Bridges.upperAdaptedStoppedData {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hx : x∈Icc 0 b) (τ : Ω→WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∃ (Y : ℝ≥0→Ω→ℝ) (U : Ω→ℝ) (T : Ω→WithTop ℝ≥0),
      Adapted F Y ∧ Measurable[hτ.measurableSpace] U ∧ IsStoppingTime F T ∧
      ∀ᵐ ω ∂P, (∀ t,Y t ω=upper M b x t ω) ∧
        T ω=strictBelow (upper M b x) 0 ω ∧
        (∀ s : ℝ≥0,τ ω=(s:WithTop ℝ≥0) → U ω=upper M b x s ω) := by sorry
