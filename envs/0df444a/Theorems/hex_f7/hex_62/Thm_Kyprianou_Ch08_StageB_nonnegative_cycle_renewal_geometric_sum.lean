-- Prove2me | Theorems.hex_f7.hex_62.Thm_Kyprianou_Ch08_StageB_nonnegative_cycle_renewal_geometric_sum
-- name    : Kyprianou.Ch08.StageB.nonnegative_cycle_renewal_geometric_sum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:10:00.330108+00:00
-- url     : https://prove2.me/theorems/f762b693-94d4-5871-b851-5667fb0c7a86
-- title:
--   Nonnegative cycle reward renewal with a unit-continuation edge
-- statement:
--   The expected rewards of restarted cycles sum to the geometric renewal value. It is finite if individual rewards and the first continuation factor are finite and either later continuation is strictly below one or its reward is zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false
open scoped ENNReal

theorem Kyprianou.Ch08.StageB.nonnegative_cycle_renewal_geometric_sum (rewards : ℕ → ℝ≥0∞) (r₀ r p₀ p : ℝ≥0∞)
    (hr₀ : r₀ ≠ ⊤) (hr : r ≠ ⊤) (hp₀ : p₀ ≠ ⊤)
    (hp : p < 1 ∨ r = 0)
    (hzero : rewards 0 = r₀)
    (hsucc : ∀ n : ℕ, rewards (n + 1) = p₀ * (p ^ n * r)) :
    (∑' n, rewards n) = r₀ + p₀ * ((1 - p)⁻¹ * r) ∧ (∑' n, rewards n) ≠ ⊤ := by sorry
