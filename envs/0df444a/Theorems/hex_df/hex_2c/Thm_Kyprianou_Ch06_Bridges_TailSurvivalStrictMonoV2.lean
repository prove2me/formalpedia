-- Prove2me | Theorems.hex_df.hex_2c.Thm_Kyprianou_Ch06_Bridges_TailSurvivalStrictMonoV2
-- name    : Kyprianou.Ch06.Bridges.TailSurvivalStrictMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:01:09.823787+00:00
-- url     : https://prove2.me/theorems/df2c4f78-b8ef-50f4-9287-db6d6237cf2e
-- title:
--   Strict survival events nest
-- statement:
--   If s < t and t-coerced lies below l, then s-coerced lies strictly below l; strict survival nesting for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: strict survival nesting.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailSurvivalStrictMonoV2
    (s t : NNReal) (l : WithTop NNReal) (hst : s < t) (htl : (t : WithTop NNReal) ≤ l) : (s : WithTop NNReal) < l := by sorry
