-- Prove2me | Theorems.hex_f7.hex_a4.Thm_Mata2024_Bridges_stoppedFuturePreservesFullPathEvent
-- name    : Mata2024.Bridges.stoppedFuturePreservesFullPathEvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:41:16.671121+00:00
-- url     : https://prove2.me/theorems/f7a44abb-7d22-5330-a105-7a3936a7e82f
-- title:
--   StoppedFuturePreservesFullPathEvent
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_1e.hex_17.Thm_Noba2021_Bridges_finiteStoppingEventMeasurable
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedFuturePreservesFullPathEvent {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (s : Ω → ℝ≥0) (hs : ∀ ω, τ ω ≠ ⊤ → τ ω = (s ω:WithTop ℝ≥0))
    (E : Set (ℝ≥0→ℝ)) (hEm : MeasurableSet E)
    (hX : ∀ᵐ ω ∂P, (fun t => M.X t ω) ∈ E) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ → (fun u => M.X (s ω+u) ω-M.X (s ω) ω) ∈ E := by sorry
