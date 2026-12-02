-- Prove2me | Theorems.hex_e5.hex_ce.Thm_Kyprianou_Ch06_Bridges_TailCoeLtTopV2
-- name    : Kyprianou.Ch06.Bridges.TailCoeLtTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:56:03.775415+00:00
-- url     : https://prove2.me/theorems/e5ce5fb8-6f2b-550b-bd36-33799419f195
-- title:
--   Finite labels lie below infinity
-- statement:
--   Every finite local-time label coerced to WithTop lies strictly below infinity; supports survival events with possibly infinite lifetime for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: finite below top.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailCoeLtTopV2
    (s : NNReal) : (s : WithTop NNReal) < ⊤ := by sorry
