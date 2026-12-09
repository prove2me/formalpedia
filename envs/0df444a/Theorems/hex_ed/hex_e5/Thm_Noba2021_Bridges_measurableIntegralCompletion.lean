-- Prove2me | Theorems.hex_ed.hex_e5.Thm_Noba2021_Bridges_measurableIntegralCompletion
-- name    : Noba2021.Bridges.measurableIntegralCompletion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:56.22605+00:00
-- url     : https://prove2.me/theorems/ede56acb-2203-554e-a348-33a41f2e9dd4
-- title:
--   Completion preserves original measurable integrations
-- statement:
--   Transport the negative core head and marked resolvent expectation between original and completed measures.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.measurableIntegralCompletion {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (hf : Measurable f) :
    (∫ ω,f ω ∂P.completion)=(∫ ω,f ω ∂P) := by sorry
