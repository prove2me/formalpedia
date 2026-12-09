-- Prove2me | Theorems.hex_dc.hex_97.Thm_Noba2021_Bridges_uniformQuadraticJumpRemainder
-- name    : Noba2021.Bridges.uniformQuadraticJumpRemainder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:58:13.546558+00:00
-- url     : https://prove2.me/theorems/dc971aeb-33ac-559e-ae69-650c04161b00
-- title:
--   Uniform quadratic bound for small compensated jumps
-- statement:
--   The second local density controls the small-jump integrand uniformly on a neighbourhood.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d6.hex_89.Thm_Noba2021_Bridges_localDensityIncrementBound
import Mathlib.Tactic
open MeasureTheory Set Noba2021
open scoped Interval
set_option autoImplicit false

theorem Noba2021.Bridges.uniformQuadraticJumpRemainder (f d e : ℝ → ℝ) (hf : Cline2 f d e) (x₀ : ℝ) (hx₀ : 0 < x₀) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧
      ∀ x z, |x-x₀| < r → |z| < r → |jumpIntegrand f d x z| ≤ C * z ^ 2 := by sorry
