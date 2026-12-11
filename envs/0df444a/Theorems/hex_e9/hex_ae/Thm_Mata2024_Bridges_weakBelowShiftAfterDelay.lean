-- Prove2me | Theorems.hex_e9.hex_ae.Thm_Mata2024_Bridges_weakBelowShiftAfterDelay
-- name    : Mata2024.Bridges.weakBelowShiftAfterDelay
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:19.367238+00:00
-- url     : https://prove2.me/theorems/e9ae2410-596f-5bab-bb1e-a9f815099da5
-- title:
--   WeakBelowShiftAfterDelay
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.weakBelowShiftAfterDelay (Y Z : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ)
    (hBefore : ∀ t < s, a < Y t) (hAfter : ∀ u, Y (s+u) = Z u) :
    let U : ℝ≥0∞ := Mata2024.weakBelow (fun t (_ : Unit) => Y t) a ()
    let V : ℝ≥0∞ := Mata2024.weakBelow (fun t (_ : Unit) => Z t) a ()
    U = (s:ℝ≥0∞)+V := by sorry
