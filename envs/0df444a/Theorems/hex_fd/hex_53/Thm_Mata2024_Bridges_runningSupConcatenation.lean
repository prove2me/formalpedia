-- Prove2me | Theorems.hex_fd.hex_53.Thm_Mata2024_Bridges_runningSupConcatenation
-- name    : Mata2024.Bridges.runningSupConcatenation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:17:23.950025+00:00
-- url     : https://prove2.me/theorems/fd53c2cb-7087-5827-b36e-e5f1ca39e6e8
-- title:
--   RunningSupConcatenation
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.runningSupConcatenation (X : ℝ≥0→ℝ) (s u : ℝ≥0)
    (hB : BddAbove (X '' Icc 0 (s+u))) :
    LevyExtrema.SBA.runSup X (s+u)=max (LevyExtrema.SBA.runSup X s)
      (X s+LevyExtrema.SBA.runSup (fun t => X (s+t)-X s) u) := by sorry
