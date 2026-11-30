-- Prove2me | Theorems.hex_e9.hex_83.Thm_RecoveryStorage3SUM_Tradeoff_query_total
-- name    : RecoveryStorage3SUM.Tradeoff.query_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:28:45.936608+00:00
-- url     : https://prove2.me/theorems/e9836732-aadc-5a3a-9bcc-2fc5e1573200
-- title:
--   Section 5.1: total query time $\widetilde O(n^{2-\delta}+n^{1+\delta+t})$
-- statement:
--   Total query time, Section 5.1 (query time complexity), p.14.
--
--   Let $n\ge3$. The query phase consists of three parts.
--
--   1. Computing the marked set $C^\star=R+B$ costs $|R|\cdot n$, where $|R|\le3n^{1-\delta}$.
--   2. Computing the sets $B_r$ and the counts $\mathrm{cong}(r)$ costs $p$ per run (Lemma 2.1), where $p\le2n^{2-\delta}\log^3 n$, over $J=c_J\log n$ runs.
--   3. All executions of $\mathrm{Recover}$, together with the computation of the $z_j(c)$, cost $T_{\mathrm{rec}}\le C\,n^{1+\delta+t}\log^4 n$.
--
--   Then the total query time satisfies
--
--   $$|R|\,n+c_J\log n\cdot p+T_{\mathrm{rec}}\le(3+2c_J+C)\bigl(n^{2-\delta}+n^{1+\delta+t}\bigr)\log^4 n,$$
--
--   that is, $\widetilde O(n^{2-\delta}+n^{1+\delta+t})$. With $\delta=\tfrac12-\varepsilon$ and $t=2\varepsilon$ this is $\widetilde O(n^{3/2+\varepsilon})$.
--
--   **Formalization Note** All quantities are real numbers, with $c_J,C\ge0$; $\log$ is the natural logarithm and powers are real powers.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1, query time complexity paragraph, p.14

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.14 (query time): computing `C⋆ = R + B` costs `|R| · n` with
`|R| ≤ 3 n^{1-δ}`; the residue counts cost `p < 2 n^{2-δ} log³ n` per run over `J = c_J log n`
runs; and the `Recover` executions cost `T_rec ≤ C n^{1+δ+t} log⁴ n`. The total is
`O((n^{2-δ} + n^{1+δ+t}) log⁴ n)`. -/
theorem query_total (n δ t cJ Rsz p Trec C : ℝ) (hn : 3 ≤ n) (hcJ : 0 ≤ cJ) (hC : 0 ≤ C)
    (hR0 : 0 ≤ Rsz) (hR : Rsz ≤ 3 * n ^ (1 - δ)) (hp0 : 0 ≤ p)
    (hp : p ≤ 2 * n ^ (2 - δ) * Real.log n ^ 3)
    (hrec : Trec ≤ C * n ^ (1 + δ + t) * Real.log n ^ 4) :
    Rsz * n + cJ * Real.log n * p + Trec ≤
      (3 + 2 * cJ + C) * (n ^ (2 - δ) + n ^ (1 + δ + t)) * Real.log n ^ 4 := by sorry

end RecoveryStorage3SUM.Tradeoff
