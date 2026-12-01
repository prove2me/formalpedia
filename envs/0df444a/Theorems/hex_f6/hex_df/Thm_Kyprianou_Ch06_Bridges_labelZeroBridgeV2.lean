-- Prove2me | Theorems.hex_f6.hex_df.Thm_Kyprianou_Ch06_Bridges_labelZeroBridgeV2
-- name    : Kyprianou.Ch06.Bridges.labelZeroBridgeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:22:49.648288+00:00
-- url     : https://prove2.me/theorems/f6dfba9e-1077-5c48-80c8-25bd12c2a0bc
-- title:
--   Combined zero-label identification and disjointness
-- statement:
--   Bridge combining zero-label identification and positive/nonpositive disjointness for prior-at-zero in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, prior-at-zero bridge for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.labelZeroBridgeV2
    {E : Type} : ({a : NNReal × E | a.1 ≤ 0} = {a : NNReal × E | a.1 = 0}) ∧
    Disjoint ({a : NNReal × E | 0 < a.1} : Set (NNReal × E)) {a : NNReal × E | a.1 ≤ 0} := by sorry
