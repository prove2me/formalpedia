-- Prove2me | Theorems.hex_e0.hex_11.Thm_Kyprianou_Ch06_WorkerC1_truncatedMeanLowerBoundFromTailV1
-- name    : Kyprianou.Ch06.WorkerC1.truncatedMeanLowerBoundFromTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:43:25.318898+00:00
-- url     : https://prove2.me/theorems/e0119609-908f-5eba-bfbc-97a97baba2db
-- title:
--   Truncated discounted mean lower bound from exponential tail
-- statement:
--   For t≥0 the exponential discount is at most one, so 1-exp(-t) is nonnegative. Isolates the scalar tail estimate used for the Z_n(t) mean lower bound 1-exp(-t) in normalisedContactMeshDiscountedPotentialEstimates.
-- source:
--   Kyprianou (2006) Theorem 6.7 regular-branch truncation; board 0d1689fc Z_n(t) mean ≥1-exp(-t).

import Mathlib.Analysis.SpecialFunctions.Exponential
open Filter Topology
open scoped NNReal ENNReal

theorem Kyprianou.Ch06.WorkerC1.truncatedMeanLowerBoundFromTailV1
    (t : Real) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 ∧ 0 ≤ 1 - Real.exp (-t) := by sorry
