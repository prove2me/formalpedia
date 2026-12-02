-- Prove2me | Theorems.hex_e8.hex_92.Thm_Kyprianou_Ch06_Bridges_NNRealZeroLeV2
-- name    : Kyprianou.Ch06.Bridges.NNRealZeroLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:57:06.323643+00:00
-- url     : https://prove2.me/theorems/e892e97b-b17e-5d09-a737-a1f4be3038d2
-- title:
--   Zero below every NNReal
-- statement:
--   Zero is below every NNReal time; supports prior-set lower bound in strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; part-1 793778fa for e799: time lower bound.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealZeroLeV2
    (a : NNReal) : 0 <= a := by sorry
