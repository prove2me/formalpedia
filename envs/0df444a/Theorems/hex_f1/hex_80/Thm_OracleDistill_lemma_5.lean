-- Prove2me | Theorems.hex_f1.hex_80.Thm_OracleDistill_lemma_5
-- name    : OracleDistill.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:36.212581+00:00
-- url     : https://prove2.me/theorems/f180390f-2ebd-5195-8720-282e6f5ddb50
-- title:
--   Lemma 5 — entropy increment bound and the floor cost 2^{n(H(2α)−H(2r/n))} ≤ ((1−α)/α)²
-- statement:
--   (Entropy cost of the floor in `r = ⌊αn⌋`; arXiv:2609.31596v1, Lemma 5, p. 31). For all `0 < x ≤ y ≤ 1/2`, `0 ≤ H(y) − H(x) ≤ (y − x) log₂((1 − x)/x)` (A8). In particular, for `0 < α ≤ 1/4` and `n ≥ 2/α`, the integer `r = ⌊αn⌋` satisfies `2^{n(H(2α) − H(2r/n))} ≤ ((1 − α)/α)²` (A9).
--
--   Differences from the source: none.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 5, p. 31

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 5** (Entropy cost of the floor in `r = ⌊αn⌋`; arXiv:2609.31596v1, Lemma 5, p. 31). For
all `0 < x ≤ y ≤ 1/2`, `0 ≤ H(y) − H(x) ≤ (y − x) log₂((1 − x)/x)` (A8). In particular, for
`0 < α ≤ 1/4` and `n ≥ 2/α`, the integer `r = ⌊αn⌋` satisfies
`2^{n(H(2α) − H(2r/n))} ≤ ((1 − α)/α)²` (A9). -/
theorem lemma_5 :
    (∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 / 2 →
      0 ≤ H2 y - H2 x ∧ H2 y - H2 x ≤ (y - x) * Real.logb 2 ((1 - x) / x)) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 / 4 → ∀ n : ℕ, 2 / α ≤ (n : ℝ) →
      (2 : ℝ) ^ ((n : ℝ) * (H2 (2 * α) - H2 (2 * (Nat.floor (α * n) : ℝ) / n))) ≤
        ((1 - α) / α) ^ 2) := by sorry

end OracleDistill
