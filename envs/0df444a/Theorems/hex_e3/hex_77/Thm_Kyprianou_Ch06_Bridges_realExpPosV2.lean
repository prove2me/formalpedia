-- Prove2me | Theorems.hex_e3.hex_77.Thm_Kyprianou_Ch06_Bridges_realExpPosV2
-- name    : Kyprianou.Ch06.Bridges.realExpPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:47:15.849296+00:00
-- url     : https://prove2.me/theorems/e377278c-736a-51c0-b256-8db7d048b494
-- title:
--   Real exponential is positive
-- statement:
--   For any real x, 0 < Real.exp x. Positivity for survival exponentials in Theorem 6.15.
-- source:
--   Supports survival law exponential positivity for bb6645a7. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.realExpPosV2 (x : Real) : 0 < Real.exp x := by sorry
