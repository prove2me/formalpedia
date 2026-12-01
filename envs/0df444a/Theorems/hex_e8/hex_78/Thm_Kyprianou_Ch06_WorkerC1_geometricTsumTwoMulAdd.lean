-- Prove2me | Theorems.hex_e8.hex_78.Thm_Kyprianou_Ch06_WorkerC1_geometricTsumTwoMulAdd
-- name    : Kyprianou.Ch06.WorkerC1.geometricTsumTwoMulAdd
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T23:57:46.206223+00:00
-- url     : https://prove2.me/theorems/e878a861-aa59-546b-802d-fef4d6499e32
-- title:
--   Geometric weighted sum (2i+1)a^i closed form
-- statement:
--   Closed form for the weighted geometric series sum (2i+1)a^i = (1+a)/(1-a)^2 for 0<=a<1. Used with a=E[D_1] to convert the finite (2i+1) bound into the uniform second-moment bound E[V_N^2]<=1+a<=2.
-- source:
--   Extracted have htsum_2ia1 from work_fix30.lean proof of Kyprianou.Ch06.WorkerC1.normalisedContactMeshDiscountedPotentialEstimates.

import Mathlib
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.geometricTsumTwoMulAdd (a : Real) (ha0 : 0 ≤ a) (ha1 : a < 1) : (∑' i : Nat, ((2*(i:Real)+1) * a ^ i)) = (1 + a) / (1 - a) ^ 2 := by sorry
