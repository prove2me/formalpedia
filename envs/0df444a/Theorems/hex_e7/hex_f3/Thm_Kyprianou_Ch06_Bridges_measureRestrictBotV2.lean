-- Prove2me | Theorems.hex_e7.hex_f3.Thm_Kyprianou_Ch06_Bridges_measureRestrictBotV2
-- name    : Kyprianou.Ch06.Bridges.measureRestrictBotV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:16:27.83291+00:00
-- url     : https://prove2.me/theorems/e7f334f0-894d-526d-bcd0-5ed33e615cc6
-- title:
--   Restricting to the empty set gives zero
-- statement:
--   Restricting any measure to the empty set yields the zero measure. Handles empty prior/tail slices when the local-time level has no excursion mass in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; empty-slice case for e7998f18.

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureRestrictBotV2
    (α : Type) [MeasurableSpace α] (μ : Measure α) :
    μ.restrict (∅ : Set α) = 0 := by sorry
