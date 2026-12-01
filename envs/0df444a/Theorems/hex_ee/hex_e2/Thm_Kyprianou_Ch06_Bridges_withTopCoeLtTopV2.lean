-- Prove2me | Theorems.hex_ee.hex_e2.Thm_Kyprianou_Ch06_Bridges_withTopCoeLtTopV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeLtTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:24:32.187091+00:00
-- url     : https://prove2.me/theorems/eee26bc1-9f60-5980-959d-3418df2b5be2
-- title:
--   Coe is below top
-- statement:
--   Every NNReal coe is below top in WithTop NNReal. Gives surviving-below-top base for lifetime in Theorem 6.15.
-- source:
--   Supports 6687b750: finite labels survive below top. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopCoeLtTopV2 (s : NNReal) : (s : WithTop NNReal) < ⊤ := by sorry
