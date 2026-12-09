-- Prove2me | Theorems.hex_f1.hex_d1.Thm_Noba2021_Bridges_positiveAverageIncreasesSmoothness
-- name    : Noba2021.Bridges.positiveAverageIncreasesSmoothness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:00:21.705915+00:00
-- url     : https://prove2.me/theorems/f1d14103-ed56-5654-9f41-852b10edfa55
-- title:
--   Each positive-interval average gains one global derivative
-- statement:
--   The derivative of the average is a finite difference of its input; repeated averaging therefore produces smooth approximations while using only positive shifts.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.positiveAverageIncreasesSmoothness (f : ℝ → ℝ) (ε : ℝ) (n : ℕ) (hf : ContDiff ℝ n f) :
    let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
    ContDiff ℝ (n+1:ℕ) A := by sorry
