-- Prove2me | Theorems.hex_e3.hex_08.Thm_Kakeya_sum_inv_sub_abs_sub_le
-- name    : Kakeya.sum_inv_sub_abs_sub_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:43:29.917589+00:00
-- url     : https://prove2.me/theorems/e308d278-613a-5c0f-910f-b40f83fa723e
-- title:
--   sum inv sub abs sub le — `∑_{j : Fin N} 1/(N - |j - i|) ≤ 3 ∑_{k ∈ Icc 1 N} 1/k`
-- statement:
--   `∑_{j : Fin N} 1/(N - |j - i|) ≤ 3 ∑_{k ∈ Icc 1 N} 1/k`.
--
--   **Formalization Note** This is the `Kakeya.sum_inv_sub_abs_sub_le` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/RowSum.lean`, lines 258–282. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

lemma Kakeya.sum_inv_sub_abs_sub_le {N : ℕ} (i : Fin N) :
    ∑ j : Fin N, (((N : ℝ) - |(j : ℝ) - (i : ℝ)|))⁻¹
      ≤ 3 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by sorry
