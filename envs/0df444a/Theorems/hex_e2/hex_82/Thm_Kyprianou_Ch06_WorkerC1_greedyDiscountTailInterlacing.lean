-- Prove2me | Theorems.hex_e2.hex_82.Thm_Kyprianou_Ch06_WorkerC1_greedyDiscountTailInterlacing
-- name    : Kyprianou.Ch06.WorkerC1.greedyDiscountTailInterlacing
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:49:38.963049+00:00
-- url     : https://prove2.me/theorems/e282b93e-f01d-5f84-bfd7-011a7534aa75
-- title:
--   Infinite discounted greedy tail interlacing bound
-- statement:
--   Two summably discounted greedy sequences with interlacing initial epochs have infinite discount sum difference between zero and the earlier initial discount.
-- source:
--   Infinite limit of finite interlacing.

import Mathlib.Data.NNReal.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Theorems.hex_e8.hex_33.Thm_Kyprianou_Ch06_WorkerC1_greedyContactInterlacing
open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.greedyDiscountTailInterlacing
    (R : WithTop NNReal → WithTop NNReal) (hR : Monotone R)
    (x y : Nat → WithTop NNReal) (hx : ∀ n, x (n+1) = R (x n))
    (hy : ∀ n, y (n+1) = R (y n))
    (h₀ : y 0 ≤ x 0) (h₁ : x 0 ≤ y 1)
    (f : WithTop NNReal → Real) (hf : Antitone f) (hn : ∀ t, 0 ≤ f t)
    (hsx : Summable (fun i => f (x i))) (hsy : Summable (fun i => f (y i))) :
    0 ≤ (∑' i, f (y i)) - (∑' i, f (x i)) ∧
      (∑' i, f (y i)) - (∑' i, f (x i)) ≤ f (y 0) := by
  sorry
