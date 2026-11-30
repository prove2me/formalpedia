-- Prove2me | Theorems.hex_f1.hex_08.Thm_Kyprianou_Ch04_exercise45CanonicalJumpAtomLimitV1
-- name    : Kyprianou.Ch04.exercise45CanonicalJumpAtomLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:21:06.012017+00:00
-- url     : https://prove2.me/theorems/f1081ff1-a1df-5e8d-9a93-01116673bd6c
-- title:
--   Exact retained marks persist in the limiting jump
-- statement:
--   Exact retained marks persist in the limiting jump
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open Filter Set Topology
open scoped NNReal
set_option autoImplicit false

/-- Exact retained marks persist in the limiting jump. -/
theorem Kyprianou.Ch04.exercise45CanonicalJumpAtomLimitV1 (A : Set (ℝ × ℝ)) (e : ℕ → ℝ)
    (he : Tendsto e atTop (nhds 0))
    (t : NNReal) (J : ℕ → ℝ) (j : ℝ)
    (hJ : Tendsto J atTop (nhds j))
    (hmark : ∀ x : ℝ, ((t : ℝ),x) ∈ A → x ≠ 0)
    (hret : ∀ n x, ((t : ℝ),x) ∈ A → e n ≤ |x| → J n = x)
    (hzero : ∀ n, (∀ x, ((t : ℝ),x) ∈ A → |x| < e n) → J n = 0) :
    ∀ x : ℝ, ((t : ℝ),x) ∈ A ↔ j = x ∧ x ≠ 0 := by
  sorry
