-- Prove2me | Theorems.hex_f8.hex_f8.Thm_Noba2021_Bridges_restartDrawdownStoppingTime
-- name    : Noba2021.Bridges.restartDrawdownStoppingTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:21:36.193652+00:00
-- url     : https://prove2.me/theorems/f8f8687c-6f02-548c-bb63-fb75e6c62aa1
-- title:
--   Restarted drawdown passage is again a stopping time
-- statement:
--   Use the adapted chronological increments, their running supremum, and the exact shift of the restarted clock.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_ca.Thm_Noba2021_Bridges_adaptedPostStopDriver
import Theorems.hex_01.hex_03.Thm_Noba2021_Bridges_adaptedRunningSupFromCadlag
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_22.hex_a9.Thm_Noba2021_Bridges_restartDrawdownClock
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.restartDrawdownStoppingTime {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (X : ℝ≥0 → Ω → ℝ) (hA : Adapted F X) (hC : ∀ ω, IsCadlag (fun t => X t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (a : ℝ) (ha : 0 ≤ a) :
    ∃ T : Ω → WithTop ℝ≥0, IsStoppingTime F T ∧ (∀ ω, τ ω = ⊤ → T ω = ⊤) ∧
      ∀ ω (s : ℝ≥0), τ ω = (s:WithTop ℝ≥0) →
        let Y (u : ℝ≥0) := X (s+u) ω-X s ω
        let R : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup Y t-Y t) a ()
        (T ω:ℝ≥0∞) = (s:ℝ≥0∞)+R := by sorry
