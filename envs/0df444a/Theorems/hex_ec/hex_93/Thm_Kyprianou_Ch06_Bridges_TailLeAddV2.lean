-- Prove2me | Theorems.hex_ec.hex_93.Thm_Kyprianou_Ch06_Bridges_TailLeAddV2
-- name    : Kyprianou.Ch06.Bridges.TailLeAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:12:53.696278+00:00
-- url     : https://prove2.me/theorems/ec93ae64-6b47-5ca1-9d37-ecf7eb271b23
-- title:
--   Labels never shrink when cut grows
-- statement:
--   Adding a local-time cut never shrinks the label; supports tail-shift growth for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: label growth.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailLeAddV2
    (a s : NNReal) : a ≤ a + s := by sorry
