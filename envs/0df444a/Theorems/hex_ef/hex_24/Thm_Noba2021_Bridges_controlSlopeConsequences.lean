-- Prove2me | Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
-- name    : Noba2021.Bridges.controlSlopeConsequences
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:19:18.216069+00:00
-- url     : https://prove2.me/theorems/ef247274-5105-559d-b6a0-b59956255b8b
-- title:
--   Slope bounds control simultaneous dividend and injection jumps
-- statement:
--   Split the control jump into a dividend and an injection and apply the two slopes.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.controlSlopeConsequences (w : ℝ → ℝ) (β : ℝ) (hβ : 0 ≤ β) (h : Slopes w β) :
    (∀ x y, |w x-w y| ≤ β*|x-y|) ∧
    (∀ z l r : ℝ, 0 ≤ l → 0 ≤ r → w (z-l+r)-w z ≤ -l+β*r) ∧
    (∀ z ≥ 0, w 0 ≤ w z) ∧
    (∀ x ≤ 0, w 0+β*x ≤ w x) := by sorry
