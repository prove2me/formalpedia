-- Prove2me | Theorems.hex_eb.hex_41.Thm_Noba2021_Bridges_runningSupRestartAtRecord
-- name    : Noba2021.Bridges.runningSupRestartAtRecord
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:24:57.09575+00:00
-- url     : https://prove2.me/theorems/eb41c142-ee9c-5fb5-b9e2-beb495baf18c
-- title:
--   Running supremum restarts at a record
-- statement:
--   Once the starting value is a record, subtract it and use the supremum of the future shifted path.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.runningSupRestartAtRecord (X : ℝ≥0 → ℝ) (s u : ℝ≥0)
    (hRecord : ∀ t < s, X t ≤ X s)
    (hB : BddAbove (X '' Icc 0 (s+u))) :
    LevyExtrema.SBA.runSup X (s+u) = X s +
      LevyExtrema.SBA.runSup (fun t => X (s+t)-X s) u := by sorry
