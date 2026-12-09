-- Prove2me | Theorems.hex_e9.hex_ed.Thm_Noba2021_Bridges_exponentialClockPreExitKernel
-- name    : Noba2021.Bridges.exponentialClockPreExitKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:21:03.049153+00:00
-- url     : https://prove2.me/theorems/e9ed02da-3a38-53fe-a403-9cf750481dbc
-- title:
--   The first-clock payoff equals the rate-shifted occupation kernel
-- statement:
--   Rewrite exponential waiting as integration against its density and retain the pre-exit indicator.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.exponentialClockPreExitKernel (h : ℝ → ℝ) (q r : ℝ) (hr : 0 < r) (S : Set ℝ)
    (hS : MeasurableSet S) :
    (∫ t, S.indicator (fun t => Real.exp (-q*t)*h t) t ∂expMeasure r) =
      r*(∫ t in Ici 0 ∩ S, Real.exp (-(q+r)*t)*h t) := by sorry
