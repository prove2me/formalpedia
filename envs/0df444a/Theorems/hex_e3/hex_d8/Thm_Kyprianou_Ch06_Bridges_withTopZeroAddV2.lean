-- Prove2me | Theorems.hex_e3.hex_d8.Thm_Kyprianou_Ch06_Bridges_withTopZeroAddV2
-- name    : Kyprianou.Ch06.Bridges.withTopZeroAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:50:54.07641+00:00
-- url     : https://prove2.me/theorems/e3d85294-129b-529b-8254-907d54df9767
-- title:
--   WithTop zero is left identity
-- statement:
--   Zero plus any WithTop NNReal element equals that element.
-- source:
--   Supports zero-base surviving sums in Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2 (e7998f18) for Theorem 6.15.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.withTopZeroAddV2 (a : WithTop NNReal) : 0 + a = a := by sorry
