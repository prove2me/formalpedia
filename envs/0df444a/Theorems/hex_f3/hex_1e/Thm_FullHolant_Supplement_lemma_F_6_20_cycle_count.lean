-- Prove2me | Theorems.hex_f3.hex_1e.Thm_FullHolant_Supplement_lemma_F_6_20_cycle_count
-- name    : FullHolant.Supplement.lemma_F_6_20_cycle_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:42:43.665168+00:00
-- url     : https://prove2.me/theorems/f31ef165-4d3b-55f3-8d08-49af19295153
-- title:
--   Lemma F.6.20 / Proposition F.6.21 — $k-1$ alternating cycles force exactly one four-cycle; $1-r\ne0$ for $r\in-\mu_N$
-- statement:
--   Two counting facts used in §F.6.5.4 (matching pencils).
--
--   1. **Exactly one four-cycle.** The union of two perfect matchings with $k$ edges each is a disjoint union of alternating even cycles; a common edge counts as a two-cycle. A cycle of length $2\ell_i$ uses $\ell_i \ge 1$ edges of each matching, so $\sum_i \ell_i = k$. If there are $b = k - 1$ components, then exactly one $\ell_i$ equals $2$ (one four-cycle) and all other $\ell_i$ equal $1$ (common edges). Abstractly: if $\ell_1, \dots, \ell_b$ are positive integers with
--   $$\ell_1 + \cdots + \ell_b = b + 1,$$
--   then every $\ell_i \in \{1, 2\}$ and exactly one $\ell_i$ equals $2$.
--   2. **Closing a common binary is nonzero.** Let $N$ be odd and $r \in -\mu_N$, i.e. $(-r)^N = 1$. Then
--   $$1 - r \neq 0.$$
--
--   Item 1 is the step in Lemma F.6.20 showing that three matching products on a line with different supports have matchings differing on exactly four variables. Item 2 is the step in Proposition F.6.21 showing that closing a common binary pair with its supported xor at phase $1$ multiplies the contraction by a nonzero scalar.
--
--   **Formalization Note.** The cycle half-lengths $\ell_i$ are a list of natural numbers; "exactly one equals $2$" is that filtering the list for $2$ leaves a list of length one.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('The union of two perfect matchings is a disjoint union of alternating even cycles, counting a common edge as a two-cycle. If there are k = m/2 edges and b components, ... Here b = k − 1, so exactly one component is a four-cycle and all other edges coincide.'), p.F-44 (PDF p.62); proof of Proposition F.6.21 ('For a binary ratio r ∈ −µN, this gives a nonzero multiple of 1 − r, nonzero because N is odd.'), p.F-44 (PDF p.62).

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace FullHolant.Supplement

theorem lemma_F_6_20_cycle_count :
    (∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.sum = l.length + 1 →
      (l.filter (fun x => x = 2)).length = 1 ∧ ∀ x ∈ l, x = 1 ∨ x = 2) ∧
    (∀ (N : ℕ) (r : ℂ), Odd N → (-r) ^ N = 1 → 1 - r ≠ 0) := by sorry

end FullHolant.Supplement
