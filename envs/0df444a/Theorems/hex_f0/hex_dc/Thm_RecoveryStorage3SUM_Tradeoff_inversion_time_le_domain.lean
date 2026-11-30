-- Prove2me | Theorems.hex_f0.hex_dc.Thm_RecoveryStorage3SUM_Tradeoff_inversion_time_le_domain
-- name    : RecoveryStorage3SUM.Tradeoff.inversion_time_le_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:55:10.218955+00:00
-- url     : https://prove2.me/theorems/f0dcbfec-69ae-5d7e-8881-85f98b6f171b
-- title:
--   Section 5.1: $T=n^{2\varepsilon}\le 2p=N$, as Lemma 2.3 requires
-- statement:
--   The inversion-time parameter fits Lemma 2.3, Sections 3 and 5.1, pp.6 and 14.
--
--   Let $n\ge1$ with $\log n\ge1$, let $\varepsilon\in[0,\tfrac12]$, and set $\delta=\tfrac12-\varepsilon$ and $t=2\varepsilon$ as in Section 5.1. Let $p\ge n^{2-\delta}\log^3 n$ be the prime of a run. Then the query-time parameter $T=n^t$ satisfies
--
--   $$T=n^{2\varepsilon}\le p\qquad\text{and}\qquad T\le 2p.$$
--
--   Lemma 2.3 (Fiat–Naor) applies to a self-map $f:[N]\to[N]$ with a time parameter $T\le N$. The FN structures of the construction invert the padded maps $G^{(k)}_i:[2p]\to[2p]$, so $N=2p$, with $T=n^t$. The inequality shows that the choice of parameters in Section 5.1 meets this side condition throughout the range $\varepsilon\in[0,1/2]$ of Theorem 1.1.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Lemma 2.3 ('For any T <= N'), p.5; Section 3 (FN structure for G_i^(k) with T = n^t), p.7; Section 5.1 ('Set delta = 1/2 - eps and t = 2 eps'), p.14

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1 with Lemma 2.3, pp.6, 14: with `δ = 1/2 - ε`, `t = 2ε` (`ε ∈ [0, 1/2]`) and a prime
`p ≥ n^{2-δ} log³ n`, the inversion-time parameter `T = n^t` satisfies `T ≤ p ≤ 2p = N`, the domain
size of the padded self-maps, as Lemma 2.3 (Fiat–Naor) requires (`T ≤ N`); assumes `log n ≥ 1`. -/
theorem inversion_time_le_domain (n ε p : ℝ) (hn : 1 ≤ n) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hlog : 1 ≤ Real.log n) (hp : n ^ (2 - (1 / 2 - ε)) * Real.log n ^ 3 ≤ p) :
    n ^ (2 * ε) ≤ p ∧ n ^ (2 * ε) ≤ 2 * p := by sorry

end RecoveryStorage3SUM.Tradeoff
