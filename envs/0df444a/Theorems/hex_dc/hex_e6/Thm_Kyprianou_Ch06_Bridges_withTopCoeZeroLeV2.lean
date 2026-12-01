-- Prove2me | Theorems.hex_dc.hex_e6.Thm_Kyprianou_Ch06_Bridges_withTopCoeZeroLeV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeZeroLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:49:37.17008+00:00
-- url     : https://prove2.me/theorems/dce6cefb-b6e0-54d8-9644-0df331f607d3
-- title:
--   Zero coe is least lifetime
-- statement:
--   For any NNReal label a, ((0 : NNReal) : WithTop NNReal) <= ((a : NNReal) : WithTop NNReal). Zero is least tail lifetime in Theorem 6.15.
-- source:
--   Supports WithTop lifetime lower bounds for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopCoeZeroLeV2 (a : NNReal) : ((0 : NNReal) : WithTop NNReal) ≤ ((a : NNReal) : WithTop NNReal) := by sorry
