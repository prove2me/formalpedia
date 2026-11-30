-- Prove2me | Theorems.hex_de.hex_79.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshDiscountGeometricBound
-- name    : Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:40:37.761787+00:00
-- url     : https://prove2.me/theorems/de7921d8-6a37-5a4c-9018-ae12b46ce75b
-- title:
--   Geometric envelope of delayed mesh exponential discounts
-- statement:
--   Positive-spacing delayed epochs have nonnegative summable exponential discounts bounded by a geometric series. Every truncated discounted cumulative sum is nonnegative and no larger than the full sum.
-- source:
--   Delayed contact mesh potential estimates.

import Mathlib
open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
    (x : Nat → WithTop NNReal) (d : NNReal) (hd : 0 < d)
    (hstep : ∀ i, x i + (d : WithTop NNReal) ≤ x (i+1)) :
    let D (i : Nat) : Real := if x i = ⊤ then 0 else Real.exp (-(((x i).untopD 0 : NNReal) : Real))
    (∀ i, 0 ≤ D i ∧ D i ≤ (Real.exp (-(d : Real)))^i) ∧
    Summable D ∧
    ∀ t : NNReal, Summable (fun i => if x i ≤ (t : WithTop NNReal) then D i else 0) ∧
      0 ≤ (∑' i, if x i ≤ (t : WithTop NNReal) then D i else 0) ∧
      (∑' i, if x i ≤ (t : WithTop NNReal) then D i else 0) ≤ ∑' i, D i := by
  sorry
