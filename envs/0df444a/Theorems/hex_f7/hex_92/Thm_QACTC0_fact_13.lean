-- Prove2me | Theorems.hex_f7.hex_92.Thm_QACTC0_fact_13
-- name    : QACTC0.fact_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:15:39.409671+00:00
-- url     : https://prove2.me/theorems/f7922901-8e49-5fcc-a006-761d862af228
-- title:
--   Fact 13 — a modulus $|S|\le m\le O(|S|^2\log n)$ separating $S\subseteq[n]$
-- statement:
--   **Fact 13** ([HWWY94, Lemma 1]). There is an absolute constant $C>0$ such that for every $n\ge2$ and every $S\subseteq[n]$ there is an integer $m$ with $|S|\le m\le C|S|^2\ln n$ and $i\not\equiv j\pmod m$ for all distinct $i,j\in S$.
--
--   Differences from the source:
--   - reading: $m\le O(|S|^2\log n)$ for every $n$ → $m\le C|S|^2\ln n$ with one absolute $C$, for $n\ge2$; reason: at $n=1$, $\log n=0$ and no $m\ge|S|=1$ meets any multiple of it; an $O$-bound in $\log n$ is read where $\log n>0$; the base changes only $C$
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Fact 13, p. 13

import Mathlib

set_option autoImplicit false

namespace QACTC0

/-- **Fact 13** ([HWWY94, Lemma 1]; arXiv:2601.03243v1, p. 13). Let `S ⊆ [n]`. There is an integer
`m` with `|S| ≤ m ≤ O(|S|² log n)` such that `i ≢ j (mod m)` for all distinct `i, j ∈ S`. One
absolute constant `C`; `n ≥ 2` (so that `log n > 0`); natural logarithm. -/
theorem fact_13 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n →
      ∃ m : ℕ, S.card ≤ m ∧ (m : ℝ) ≤ C * (S.card : ℝ) ^ 2 * Real.log n ∧
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i % m ≠ j % m := by sorry

end QACTC0
