-- Prove2me | Theorems.hex_dc.hex_09.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_poisson_tail
-- name    : RecoveryStorage3SUM.Tradeoff.sample_hits_poisson_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:57.038141+00:00
-- url     : https://prove2.me/theorems/dc097283-3934-5268-a2c5-1af2d9aac59f
-- title:
--   Lemma 4.1: $\Pr[|R\cap W|\ge k]\le(m|W|/N)^k/k!$
-- statement:
--   A Poisson-type upper tail for the number of witnesses in the random sample of Lemma 4.1 (p.10).
--
--   Let $W\subseteq U$ be finite sets with $|U|=N>0$ and $|W|=w$, let $m\le N$, and let $k\in\mathbb N$. For a uniformly random $m$-element subset $R\subseteq U$,
--
--   $$\Pr\bigl[\,|R\cap W|\ge k\,\bigr]\ \le\ \frac{1}{k!}\Bigl(\frac{m\,w}{N}\Bigr)^{k}.$$
--
--   The quantity $\mu=mw/N$ is the expected number of sampled elements of $W$. In Lemma 4.1 ($N=n$, $W$ the $\mathrm{count}(c)$ witnesses of a value $c$, $m=|R|$) this gives a Poisson-type tail for the number of sampled witnesses around its mean $|R|\,\mathrm{count}(c)/n$. For instance, a value with $\mu\le1$ has $k$ or more sampled witnesses with probability at most $1/k!$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (random sample R, count(c) witnesses of c), p.10; Poisson-type tail of the hypergeometric count

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Poisson-type upper tail of the number of witnesses in the sample `R` of Lemma 4.1 (p.10): for
`W ⊆ U` with `|U| = N > 0`, `m ≤ N` and every `k`, a uniformly random `m`-subset `R` of `U` satisfies
`Pr[|R ∩ W| ≥ k] ≤ (m |W| / N)^k / k!`. -/
theorem sample_hits_poisson_tail {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U)
    (m k : ℕ) (hm : m ≤ U.card) (hN : 0 < U.card) :
    (((U.powersetCard m).filter (fun R => k ≤ (R ∩ W).card)).card : ℝ) /
        (U.card.choose m : ℝ) ≤
      ((m : ℝ) * W.card / U.card) ^ k / (k.factorial : ℝ) := by sorry

end RecoveryStorage3SUM.Tradeoff
