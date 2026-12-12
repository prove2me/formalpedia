-- Prove2me | Theorems.hex_e9.hex_26.Thm_Kyprianou_Ch05_summableSignedPrefixCompactRangeNullV1
-- name    : Kyprianou.Ch05.summableSignedPrefixCompactRangeNullV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:38:19.808257+00:00
-- url     : https://prove2.me/theorems/e9264985-78f4-57c3-98ff-8836d75bc83a
-- title:
--   Compact signed prefix ranges of absolutely summable families are null
-- statement:
--   Factor a signed prefix path through the absolute variation clock, which lies in a compact null set. Transfer its range by a one-Lipschitz map.
-- source:
--   Kyprianou (2006), Exercise 5.9; deterministic variation clock

import Mathlib
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.summableSignedPrefixCompactRangeNullV1
    (j : ℝ≥0 → ℝ) (hj : Summable (fun s => |j s|)) (T : ℝ≥0) :
    volume (closure ((fun t => ∑' s, if s ≤ t then j s else 0) '' Icc 0 T)) = 0 := by sorry
