-- Prove2me | Theorems.hex_e8.hex_33.Thm_Kyprianou_Ch06_WorkerC1_greedyContactInterlacing
-- name    : Kyprianou.Ch06.WorkerC1.greedyContactInterlacing
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:55:30.545052+00:00
-- url     : https://prove2.me/theorems/e833cd5b-c4a2-5e74-91fa-c8e47da4689d
-- title:
--   Greedy delayed contact meshes interlace with one-point weighted discrepancy
-- statement:
--   Two greedy contact meshes with the same monotone successor map, whose initial epochs interlace, remain interlaced. For every finite truncation and nonnegative decreasing weight, the weighted count discrepancy lies between zero and the initial weight.
-- source:
--   Kingman regenerative-set local-time construction; Bertoin (1999), §2.1; deterministic renewal-mesh comparison.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.greedyContactInterlacing
    (R : WithTop NNReal → WithTop NNReal) (hR : Monotone R)
    (x y : Nat → WithTop NNReal)
    (hx : ∀ n, x (n+1) = R (x n))
    (hy : ∀ n, y (n+1) = R (y n))
    (h₀ : x 0 ≤ y 0) (h₁ : y 0 ≤ x 1)
    (f : WithTop NNReal → Real) (hf : Antitone f)
    (hn : ∀ t, 0 ≤ f t) (N : Nat) :
    (∀ n, x n ≤ y n ∧ y n ≤ x (n+1)) ∧
    0 ≤ (∑ i ∈ Finset.range N, f (x i)) - (∑ i ∈ Finset.range N, f (y i)) ∧
    (∑ i ∈ Finset.range N, f (x i)) - (∑ i ∈ Finset.range N, f (y i)) ≤ f (x 0) := by
  sorry
