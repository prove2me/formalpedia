-- Prove2me | Theorems.hex_eb.hex_e8.Thm_Kakeya_sum_fin_dist_le
-- name    : Kakeya.sum_fin_dist_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:42:41.759852+00:00
-- url     : https://prove2.me/theorems/ebe852f5-8c3f-5043-bf54-8e9ddc1fe78c
-- title:
--   sum fin dist le — A distance sum over `Fin N` is dominated by `f 0` plus twice the harmonic sum
-- statement:
--   A distance sum over `Fin N` is dominated by `f 0` plus twice the harmonic sum.
--
--   **Formalization Note** This is the `Kakeya.sum_fin_dist_le` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/RowSum.lean`, lines 212–247. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

lemma Kakeya.sum_fin_dist_le {N : ℕ} (i : Fin N) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc 1 N, 0 ≤ f k) :
    ∑ j : Fin N, f (Nat.dist (j : ℕ) (i : ℕ)) ≤ f 0 + 2 * ∑ k ∈ Finset.Icc 1 N, f k := by sorry
