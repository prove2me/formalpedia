-- Prove2me | Theorems.hex_f1.hex_39.Thm_RecoveryStorage3SUM_Tradeoff_ideal_inverter_space
-- name    : RecoveryStorage3SUM.Tradeoff.ideal_inverter_space
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:22:58.018248+00:00
-- url     : https://prove2.me/theorems/f1391bfb-ad75-5102-b333-3d9e6cf493ba
-- title:
--   Section 1: an ideal inverter gives space $2Lp/n^{2\epsilon}\le 24n^{2-2\epsilon}\log^5 n$
-- statement:
--   Space with an ideal inverter, from Section 1, p.3: 'an ideal inverter would improve our space to $\tilde O(n^{2-2\epsilon})$ at the same query time'.
--
--   Let $n>1$ and $\varepsilon\in\mathbb R$. Let $Lp$ denote the product of the number of parts $L=6n^\delta\log^2n$ and the prime $p<2n^{2-\delta}\log^3n$, so that $Lp\le12n^2\log^5n$. Then
--
--   $$\frac{2\,Lp}{n^{2\varepsilon}}\le24\,n^{2-2\varepsilon}\log^5n .$$
--
--   An ideal inverter, with space times query time $S\cdot T=\tilde O(N)$ on a domain of size $N$, would need space $N/T=2p/T$ for each map $G^{(k)}_i:[2p]\to[2p]$. Over the $L$ maps of a partition the space is $2Lp/T$. With the query-time parameter $T=n^t$ and $t=2\varepsilon$ from Section 5.1, the bound shows that this space is $\tilde O(n^{2-2\varepsilon})$, compared with $\tilde O(n^{2-\varepsilon})$ for the Fiat–Naor inverter.
--
--   **Formalization Note** $Lp$ is a single real parameter. The bound $Lp\le12n^2\log^5n$ is the conclusion of the platform theorem `RecoveryStorage3SUM.Tradeoff.Lp_bound`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1 ('an ideal inverter would improve our space to O~(n^{2-2eps}) at the same query time O~(n^{3/2+eps})'), p.3; parameters L, p, T=n^t, t=2eps from Sections 3 and 5.1

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 1, p.3 ("an ideal inverter would improve our space to `Õ(n^{2-2ε})`"): with an
ideal inverter of size `N/T` on the domain `N = 2p`, the `L` structures of a partition take
`L · 2p / T` space; using `Lp ≤ 12 n² log⁵ n` and `T = n^{2ε}`, this is at most
`24 n^{2-2ε} log⁵ n`. -/
theorem ideal_inverter_space (n ε Lp : ℝ) (hn : 1 < n)
    (hLp : Lp ≤ 12 * n ^ (2 : ℝ) * Real.log n ^ 5) :
    2 * Lp / n ^ (2 * ε) ≤ 24 * n ^ (2 - 2 * ε) * Real.log n ^ 5 := by sorry

end RecoveryStorage3SUM.Tradeoff
