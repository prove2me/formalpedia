-- Prove2me | Theorems.hex_f0.hex_91.Thm_Kyprianou_Ch06_Bridges_shiftLtOfLeOfLtV2
-- name    : Kyprianou.Ch06.Bridges.shiftLtOfLeOfLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:20:19.39041+00:00
-- url     : https://prove2.me/theorems/f091226e-351c-5ca4-8263-c38c82df1217
-- title:
--   Weak then strict gives strict
-- statement:
--   If a <= b and b < c then a < c for NNReal labels. Chains survival through strict tail in Theorem 6.15.
-- source:
--   Supports 6687b750 survival chaining through strict tail windows. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtOfLeOfLtV2 (a b c : NNReal) (hab : a ≤ b) (hbc : b < c) : a < c := by sorry
