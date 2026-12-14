-- Prove2me | Theorems.hex_e8.hex_09.Thm_Kakeya_schur_test_ennreal
-- name    : Kakeya.schur_test_ennreal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:39:31.150465+00:00
-- url     : https://prove2.me/theorems/e80945b7-f791-5947-b013-ec7e34da534a
-- title:
--   schur test ennreal — Schur test in `ℝ≥0∞`
-- statement:
--   For a finite index type, a symmetric nonnegative-extended-real kernel $B$ with row sums at most $M$, and nonnegative weights $c$, prove $$\sum_{i,j}c_ic_jB_{ij}\le2M\sum_i c_i^2.$$ This is the Schur-test estimate used for the Kakeya operator.
--
--   **Formalization Note** This is the `Kakeya.schur_test_ennreal` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Operator.lean`, lines 30–66. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/Operator.lean

The `L²` bound for the (smeared) Kakeya operator, in the finite/discrete setting: for the `N`
equally spaced directions `πi/N` and tubes of width `2h` with `Nh = 1`, the second moment of
the tube averages of `χ_S` is at most `(1 + log N) · |S|`.  No `L²` spaces are needed: the
only function fed to the operator is `χ_S`, so every quantity is a `volume`.
-/
import Mathlib


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Finset

theorem Kakeya.schur_test_ennreal {ι : Type*} [Fintype ι] {B : ι → ι → ℝ≥0∞}
    (hsym : ∀ i j, B i j = B j i) {M : ℝ≥0∞} (hM : ∀ i, ∑ j, B i j ≤ M) (c : ι → ℝ≥0∞) :
    ∑ i, ∑ j, c i * c j * B i j ≤ 2 * M * ∑ i, c i ^ 2 := by sorry
