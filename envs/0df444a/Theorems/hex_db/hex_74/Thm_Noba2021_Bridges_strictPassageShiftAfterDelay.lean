-- Prove2me | Theorems.hex_db.hex_74.Thm_Noba2021_Bridges_strictPassageShiftAfterDelay
-- name    : Noba2021.Bridges.strictPassageShiftAfterDelay
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:26:09.131408+00:00
-- url     : https://prove2.me/theorems/db7422f4-8673-5214-aee5-f5c9aee3efea
-- title:
--   Strict passage shifts after a deterministic delay
-- statement:
--   When there is no crossing up to the delay, translate the set of strict crossing times and its infimum.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.strictPassageShiftAfterDelay (Y Z : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ)
    (hBefore : ∀ t ≤ s, Y t ≤ a) (hAfter : ∀ u, Y (s+u) = Z u) :
    let U : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => Y t) a ()
    let V : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => Z t) a ()
    U = (s:ℝ≥0∞)+V := by sorry
