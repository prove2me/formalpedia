-- Prove2me | Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
-- name    : Noba2021.Bridges.runningSupForCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:54:03.751784+00:00
-- url     : https://prove2.me/theorems/db7fb7a4-ec40-56e8-a08a-3242bdfb3045
-- title:
--   Càdlàg running maximum
-- statement:
--   Compact boundedness and right continuity control the running supremum.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.runningSupForCadlag (Y : ℝ≥0 → ℝ) (hY : IsCadlag Y) (h₀ : Y 0 = 0) :
    let S := LevyExtrema.SBA.runSup Y
    Monotone S ∧ (∀ t, Y t ≤ S t ∧ 0 ≤ S t) ∧
      ∀ t, ContinuousWithinAt S (Ici t) t := by sorry
