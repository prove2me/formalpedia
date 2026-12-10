-- Prove2me | Theorems.hex_f7.hex_1e.Thm_Mata2024_Bridges_drawdownContinuousLowerRegular
-- name    : Mata2024.Bridges.drawdownContinuousLowerRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:40.922137+00:00
-- url     : https://prove2.me/theorems/f71efe42-c603-54aa-b706-ae208ad5b0a5
-- title:
--   Continuity of drawdown passage levels under lower regularity
-- statement:
--   Quasi-left-continuity and the lower regularity of the shifted process rule out a discrepancy between left and right limits of the drawdown passage clock.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.drawdownContinuousLowerRegular {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0) (Y : ℝ≥0 → Ω → ℝ) (hYa : Adapted F Y)
    (hYr : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t)
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω)
    (a : ℝ) :
    ∀ᵐ ω ∂P, @ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove Y b ω) a := by sorry
