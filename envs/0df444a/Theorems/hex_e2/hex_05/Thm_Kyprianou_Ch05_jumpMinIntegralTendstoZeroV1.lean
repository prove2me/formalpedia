-- Prove2me | Theorems.hex_e2.hex_05.Thm_Kyprianou_Ch05_jumpMinIntegralTendstoZeroV1
-- name    : Kyprianou.Ch05.jumpMinIntegralTendstoZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:04:17.359546+00:00
-- url     : https://prove2.me/theorems/e205bd43-cbbe-5360-b8cf-844f49153dcc
-- title:
--   jumpMinIntegralTendstoZeroV1
-- statement:
--   The truncated jump-size integral tends to zero by dominated convergence under the Lévy integrability condition.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), near-zero creeping

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.jumpMinIntegralTendstoZeroV1
    (Pi : Measure ℝ)
    (hPi : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min (1 : ℝ) z) ∂Pi) < ⊤) :
    Tendsto (fun x : ℝ => ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min x z) ∂Pi)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by sorry
