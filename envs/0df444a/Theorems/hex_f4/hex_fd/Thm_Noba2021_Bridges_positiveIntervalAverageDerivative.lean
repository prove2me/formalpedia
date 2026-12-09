-- Prove2me | Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
-- name    : Noba2021.Bridges.positiveIntervalAverageDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:15:39.74867+00:00
-- url     : https://prove2.me/theorems/f4fd9628-a6c1-5b21-9fa7-2be99d7a09d1
-- title:
--   Positive interval averaging gains one derivative from a continuous payoff
-- statement:
--   Express the interval average as a translated primitive difference.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem Noba2021.Bridges.positiveIntervalAverageDerivative (f : ℝ → ℝ) (ε : ℝ) (hf : Continuous f) :
    let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
    (∀ x, HasDerivAt A ((f (x+2*ε)-f (x+ε))/ε) x) ∧ ContDiff ℝ 1 A := by sorry
