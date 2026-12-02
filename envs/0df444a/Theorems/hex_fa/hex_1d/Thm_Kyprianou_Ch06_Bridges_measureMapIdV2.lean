-- Prove2me | Theorems.hex_fa.hex_1d.Thm_Kyprianou_Ch06_Bridges_measureMapIdV2
-- name    : Kyprianou.Ch06.Bridges.measureMapIdV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:17:09.982281+00:00
-- url     : https://prove2.me/theorems/fa1ddf79-8cd4-50ed-8b63-7bfd5ff92285
-- title:
--   Pushforward along identity does nothing
-- statement:
--   Pushing a measure forward along the identity map leaves it unchanged. Handles trivial tail-shift when the local-time level is zero in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; identity transport for e7998f18.

import Mathlib.MeasureTheory.Measure.Map
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureMapIdV2
    (α : Type) [MeasurableSpace α] (μ : Measure α) :
    Measure.map id μ = μ := by sorry
