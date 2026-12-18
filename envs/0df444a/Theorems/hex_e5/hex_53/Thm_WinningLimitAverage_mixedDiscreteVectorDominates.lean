-- Prove2me | Theorems.hex_e5.hex_53.Thm_WinningLimitAverage_mixedDiscreteVectorDominates
-- name    : WinningLimitAverage.mixedDiscreteVectorDominates
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:24.608556+00:00
-- url     : https://prove2.me/theorems/e5532fd7-0795-5d51-8345-91dbba1704e1
-- title:
--   Lemma 4.6 — a non-too-good $\beta_0\in\mathrm{DS}$ dominates $k$ given vectors on a $\frac{k+1}{2k}-n^{-1/3}$ fraction
-- statement:
--   Fix any $m$ and $n\ge1$, and any $k\ge1$ vectors $\beta_1,\dots,\beta_k\in\mathrm{DS}$, $\beta_i=(\beta_{i,v})_{v\in[n]}$. If $B(\beta_i)>(\frac{2\ln m}{m})^{\frac{n^4-1}{n^4}}$ for each $i\in[k]$ and $\frac{\exp(2n^{1/3})}{n^4}>k$, then there exists $\beta_0=(\beta_{0,v})_{v\in[n]}\in\mathrm{DS}$ such that
--   $$B(\beta_0)>\frac{2\ln m}{m}\quad\text{and}\quad\forall i\in[k],\ \ |\{v\in[n]:\beta_{0,v}\ge\beta_{i,v}\}|\ge\Big(\frac{k+1}{2k}-n^{-1/3}\Big)n.$$
--
--   Differences from the source:
--   - encoding: β_1, …, β_k with i ∈ [k] → β : Fin k → Fin n → ℝ, β i is the paper's β_{i+1}; reason: 0-based indices; same family
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Lemma 4.6, printed pp. 25–26, PDF 26–27 (proof printed pp. 29–33)

import Mathlib
import Definitions.hex_97.hex_5b.Def_WinningLimitAverage_DiscreteScores

namespace WinningLimitAverage

/-- **Lemma 4.6** (arXiv:2602.04815v1, printed pp. 25–26, PDF 26–27). Fix any `m` and `n`, and any
`k` vectors `β_1, …, β_k ∈ DS`. If `B(β_i) > (2 ln m/m)^{(n⁴−1)/n⁴}` for each `i ∈ [k]`, then
there exists `β_0 ∈ DS` with `B(β_0) > 2 ln m/m` and, for all `i ∈ [k]`,
`|{v ∈ [n] : β_{0,v} ≥ β_{i,v}}| ≥ ((k+1)/(2k) − n^{−1/3}) · n`, when `exp(2 n^{1/3})/n⁴ > k`.

**Formalization Note** `k ∈ ℕ⁺` and `n ∈ ℕ⁺` (the paper's standing conventions); `β i` is the
paper's `β_{i+1}`. -/
theorem mixedDiscreteVectorDominates (n m k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hnk : (k : ℝ) < Real.exp (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) / (n : ℝ) ^ 4)
    (β : Fin k → Fin n → ℝ) (hβ : ∀ i, β i ∈ DS n m)
    (hB : ∀ i, dsBase m ^ (((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4) < scoreSummary n (β i)) :
    ∃ β₀ ∈ DS n m, dsBase m < scoreSummary n β₀ ∧
      ∀ i, (((k : ℝ) + 1) / (2 * k) - (n : ℝ) ^ (-(1 : ℝ) / 3)) * n ≤
        ((Finset.univ.filter fun v => β i v ≤ β₀ v).card : ℝ) := by sorry

end WinningLimitAverage
