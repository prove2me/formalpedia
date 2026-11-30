-- Prove2me | Theorems.hex_e2.hex_58.Thm_RecoveryStorage3SUM_Tradeoff_sample_miss_chebyshev
-- name    : RecoveryStorage3SUM.Tradeoff.sample_miss_chebyshev
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:05:39.79346+00:00
-- url     : https://prove2.me/theorems/e25829d7-5305-53d4-a406-41eb9f582074
-- title:
--   Lemma 4.1 via Chebyshev: $\Pr[R\cap W=\emptyset]\le(N-w)(N-m)/(mw(N-1))$
-- statement:
--   A second-moment form of the miss bound in Lemma 4.1 (p.10).
--
--   Let $W\subseteq U$ be finite sets with $|U|=N\ge2$ and $|W|=w\ge1$, and let $1\le m\le N$. For a uniformly random $m$-element subset $R\subseteq U$,
--
--   $$\Pr[R\cap W=\emptyset]\;\le\;\frac{(N-w)(N-m)}{m\,w\,(N-1)} .$$
--
--   In Lemma 4.1 ($N=n$, $W$ the $\mathrm{count}(c)$ witnesses of a heavy value $c$, $m=|R|$), the right-hand side is at most $n/(|R|\,\mathrm{count}(c))\le1/(3\log^2n)$. So the sample hits a witness of every fixed heavy value with probability $1-O(1/\log^2n)$, by Chebyshev's inequality alone. The paper's exponential bound $e^{-|R|\mathrm{count}(c)/n}$ is what makes the union bound over all heavy values work.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (R misses every witness of a heavy value with small probability), p.10; second-moment (Chebyshev) version

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Second-moment form of the miss bound of Lemma 4.1 (p.10): for `W ⊆ U` with `|U| = N ≥ 2`,
`|W| = w ≥ 1` and `1 ≤ m ≤ N`, the fraction of `m`-subsets `R` of `U` missing `W` is at most
`(N - w)(N - m) / (m w (N - 1))` (Chebyshev's inequality for the hypergeometric count). -/
theorem sample_miss_chebyshev {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ)
    (hm : m ≤ U.card) (hN : 2 ≤ U.card) (hm1 : 1 ≤ m) (hw1 : 1 ≤ W.card) :
    (((U.powersetCard m).filter (fun R => R ∩ W = ∅)).card : ℝ) / (U.card.choose m : ℝ) ≤
      ((U.card : ℝ) - W.card) * ((U.card : ℝ) - m) / ((m : ℝ) * W.card * ((U.card : ℝ) - 1)) := by sorry

end RecoveryStorage3SUM.Tradeoff
