-- Prove2me | Theorems.hex_f2.hex_c0.Thm_Kyprianou_Ch06_WorkerC1_renewalSecondMomentCoeffBoundV1
-- name    : Kyprianou.Ch06.WorkerC1.renewalSecondMomentCoeffBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:38:21.779919+00:00
-- url     : https://prove2.me/theorems/f2c07372-83b0-425e-85d2-85a368847f85
-- title:
--   Renewal second-moment coefficient bound for normalised contact mesh
-- statement:
--   For discount means 0≤r≤q<1 with c=1-q, the renewal second-moment coefficient c*(1+q)/(1-r) is at most 2. This isolates the pure inequality used in WorkerC1.normalisedContactMeshDiscountedPotentialEstimates to bound E[V_n^2]≤2 from r_n≤q_n, without any Levy-process hypotheses.
-- source:
--   Kyprianou (2006) Theorem 6.7 regular-branch renewal estimate; board strategy 0d1689fc E[V_n^2]=c(1+q)/(1-r)≤2 since r≤q.

import Mathlib
open Filter Topology
open scoped NNReal ENNReal

theorem Kyprianou.Ch06.WorkerC1.renewalSecondMomentCoeffBoundV1
    (q r : Real) (hr0 : 0 ≤ r) (hrq : r ≤ q) (hq1 : q < 1) :
    (1 - q) * (1 + q) / (1 - r) ≤ 2 := by sorry
