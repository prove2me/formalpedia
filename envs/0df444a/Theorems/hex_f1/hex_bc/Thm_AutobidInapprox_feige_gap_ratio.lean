-- Prove2me | Theorems.hex_f1.hex_bc.Thm_AutobidInapprox_feige_gap_ratio
-- name    : AutobidInapprox.feige_gap_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:30:24.058225+00:00
-- url     : https://prove2.me/theorems/f1bc2dd1-359d-58fa-81ad-6f7ffcef5376
-- title:
--   From Feige's gap $1-1/e$ to the factors $e/(e-1)$ and $2e/(2e-1)$
-- statement:
--   This is the arithmetic that turns Feige's MaxCover gap (Theorem 4.2) into the approximation factors of Theorem 4.5 (revenue) and Theorem 4.9 (welfare).
--
--   In the NO case of Theorem 4.2, at most a $1-1/e+\delta$ fraction of the clauses can be satisfied. Normalized per clause, this gives revenue at most $1-1/e+\delta$ against $1$ in the YES case, and welfare at most $2-1/e+\delta$ against $2$ in the YES case. The lemma states that for every $\varepsilon>0$ there is $\delta_0>0$ such that, for all $0\le\delta\le\delta_0$,
--
--   1. $$\Bigl(\frac{e}{e-1}-\varepsilon\Bigr)\Bigl(1-\frac1e+\delta\Bigr)\le 1,$$
--
--   2. $$\Bigl(\frac{2e}{2e-1}-\varepsilon\Bigr)\Bigl(2-\frac1e+\delta\Bigr)\le 2 .$$
--
--   In other words, a $(e/(e-1)-\varepsilon)$-approximation of revenue, or a $(2e/(2e-1)-\varepsilon)$-approximation of welfare, would separate the YES and NO cases once the soundness parameter $\delta$ is small enough. This is why the reductions achieve exactly these factors.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Theorem 4.2 combined with Theorems 4.5 and 4.9 (pp. 19-22; proofs pp. 33-36, 'combining with Theorem 4.2, the claim follows')

import Mathlib

namespace AutobidInapprox

/-- **From Feige's gap to the approximation factors of Theorems 4.5 and 4.9**
(arXiv:2602.09110v1, pp. 20-22 and 33-36). For every `ε > 0` there is `δ₀ > 0` such that for all
`0 ≤ δ ≤ δ₀`: a factor `e/(e−1) − ε` times the NO-case fraction `1 − 1/e + δ` of Theorem 4.2 is
at most `1`, and a factor `2e/(2e−1) − ε` times the NO-case welfare `2 − 1/e + δ` (per clause,
normalized) is at most `2`, the YES-case welfare per clause. -/
theorem feige_gap_ratio (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
      (Real.exp 1 / (Real.exp 1 - 1) - ε) * (1 - Real.exp (-1) + δ) ≤ 1 ∧
      (2 * Real.exp 1 / (2 * Real.exp 1 - 1) - ε) * (2 - Real.exp (-1) + δ) ≤ 2 := by
  sorry

end AutobidInapprox
