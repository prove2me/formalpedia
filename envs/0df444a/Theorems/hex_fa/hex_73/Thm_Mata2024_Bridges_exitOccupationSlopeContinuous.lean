-- Prove2me | Theorems.hex_fa.hex_73.Thm_Mata2024_Bridges_exitOccupationSlopeContinuous
-- name    : Mata2024.Bridges.exitOccupationSlopeContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:45:35.620124+00:00
-- url     : https://prove2.me/theorems/fa733577-7277-5c62-8ffc-4edb5985c9cd
-- title:
--   ExitOccupationSlopeContinuous
-- statement:
--   Dominated convergence gives continuity of the actual killed slope occupation on the interior.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem Mata2024.Bridges.exitOccupationSlopeContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x C : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b)
    (w : ℝ→ℝ) (hc : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0,∀ y ≥ x,0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    ContinuousAt (fun y => exitOccupation M q b y (rightSlope w)) x := by sorry
