-- Prove2me | Theorems.hex_e2.hex_6b.Thm_RecoveryStorage3SUM_Tradeoff_pairs_le_p
-- name    : RecoveryStorage3SUM.Tradeoff.pairs_le_p
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:17:41.706285+00:00
-- url     : https://prove2.me/theorems/e26bb140-37f7-5929-98b9-cf5e461785c9
-- title:
--   Section 4.1: $n^2/L\le p$ for $L=6n^\delta\log^2 n$, $p\ge n^{2-\delta}\log^3 n$
-- statement:
--   Parameter check $n^2/L\le p$, Section 4.1, p.10.
--
--   Let $n>0$ with $\log n\ge1$, let $\delta\in\mathbb R$, and let $p\ge n^{2-\delta}\log^3 n$ (every prime of the sampling range $[n^{2-\delta}\log^3 n,\,2n^{2-\delta}\log^3 n)$ qualifies). With $L=6n^\delta\log^2 n$,
--
--   $$\frac{n^2}{L}=\frac{n^2}{6n^\delta\log^2 n}\le p.$$
--
--   Each set $A^{(k)}_i\times B$ has $(n/L)\cdot n=n^2/L$ pairs. The definition of the padded self-map $G^{(k)}_i:[2p]\to[2p]$ identifies these pairs with the first $n^2/L$ points of $[2p]$, which requires $n^2/L\le p$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, definition of G_i^(k) ('Then n^2/L <= p pairs of A_i^(k) x B are identified with the first n^2/L points of [2p]'), p.10; parameters from Section 3, p.6

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 4.1, p.10 (`n²/L ≤ p`): with `L = 6 n^δ log² n` parts and a prime
`p ≥ n^{2-δ} log³ n`, each set `A_i^(k) × B` has `n²/L ≤ p` pairs, so the pairs fit into the
first `p` points of the domain `[2p]` of the padded self-map (assuming `log n ≥ 1`). -/
theorem pairs_le_p (n δ p : ℝ) (hn : 0 < n) (hlog : 1 ≤ Real.log n)
    (hp : n ^ (2 - δ) * Real.log n ^ 3 ≤ p) :
    n ^ (2 : ℝ) / (6 * n ^ δ * Real.log n ^ 2) ≤ p := by sorry

end RecoveryStorage3SUM.Tradeoff
