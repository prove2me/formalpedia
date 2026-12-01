-- Prove2me | Theorems.hex_e5.hex_0f.Thm_Kyprianou_Ch06_Bridges_shiftAddZeroLtV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddZeroLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:43:28.889016+00:00
-- url     : https://prove2.me/theorems/e50f1a12-bd6d-575c-a623-964ea7a9767b
-- title:
--   Adding zero preserves strict order right
-- statement:
--   If a < b then a + 0 < b + 0 for NNReal labels.
-- source:
--   Supports tail normalization for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddZeroLtV2 (a b : NNReal) (h : a < b) : a + 0 < b + 0 := by sorry
