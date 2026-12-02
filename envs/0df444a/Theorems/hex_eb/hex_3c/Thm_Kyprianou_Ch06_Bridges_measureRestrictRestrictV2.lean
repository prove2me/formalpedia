-- Prove2me | Theorems.hex_eb.hex_3c.Thm_Kyprianou_Ch06_Bridges_measureRestrictRestrictV2
-- name    : Kyprianou.Ch06.Bridges.measureRestrictRestrictV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:05:27.071823+00:00
-- url     : https://prove2.me/theorems/eb3c79ef-3e35-5978-9845-9f5b83986b03
-- title:
--   Iterated restriction equals restriction to the intersection
-- statement:
--   Restricting a measure to s then to t equals restricting to s cap t. Supports prior restriction iteration in Theorem 6.15 strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; prior iteration for part 1 e7998f18.

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureRestrictRestrictV2
    (α : Type) [MeasurableSpace α] (μ : Measure α) (s t : Set α)
    (ht : MeasurableSet t) :
    (μ.restrict s).restrict t = μ.restrict (s ∩ t) := by sorry
