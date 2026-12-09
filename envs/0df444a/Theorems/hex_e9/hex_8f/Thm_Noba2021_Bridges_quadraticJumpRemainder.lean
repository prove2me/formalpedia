-- Prove2me | Theorems.hex_e9.hex_8f.Thm_Noba2021_Bridges_quadraticJumpRemainder
-- name    : Noba2021.Bridges.quadraticJumpRemainder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:23:54.487562+00:00
-- url     : https://prove2.me/theorems/e98f73a9-6009-5c9d-b312-733acc7ccd4b
-- title:
--   Quadratic compensated jump remainder
-- statement:
--   The benchmark second-order density implies a local quadratic bound for the compensated jump increment at a positive reserve.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d6.hex_89.Thm_Noba2021_Bridges_localDensityIncrementBound
import Mathlib.Tactic
open MeasureTheory Set Noba2021
open scoped Interval
set_option autoImplicit false

theorem Noba2021.Bridges.quadraticJumpRemainder (f d e : ℝ → ℝ) (hf : Cline2 f d e) (x : ℝ) (hx : 0 < x) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧
      ∀ z, |z| < r → |jumpIntegrand f d x z| ≤ C * z ^ 2 := by sorry
