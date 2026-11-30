-- Prove2me | Theorems.hex_fe.hex_e3.Thm_MetricTSPSublinear_greedy_net_queries
-- name    : MetricTSPSublinear.greedy_net_queries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:12.899442+00:00
-- url     : https://prove2.me/theorems/fee31608-095e-5796-bc8c-8daabbb549b1
-- title:
--   Greedy $r$-net has $|N|=O(M/r)$ and uses $O(nM/r)$ queries
-- statement:
--   The size and query bound for greedy $r$-nets in the overview of Azarmehr–Behnezhad (Section 2.2.1): "Since there exists a Hamiltonian cycle of length at most $2M$, any $r$-net $N$ satisfies $|N|\le O(M/r)$. Furthermore, one can compute an $r$-net greedily using $O(|N|\cdot n)$ queries, by repeatedly adding a vertex $v$ with $d(v,N)>r$ to $N$ and querying all its distances." With $r=M/n^{1-a/10}$, this gives $|N|=O(n^{1-a/10})$ and $O(n^{2-a/10})$ queries (Section 9.4).
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ with MST weight $M$, and $r>0$. The greedy procedure scans $0,1,\dots,n-1$ in order with a current set $N$ (initially empty) and a query counter $c$. Scanning $v$ costs $|N|$ queries, and $v$ is added if $d(v,u)>r$ for all $u\in N$.
--
--   **Claim.** The output $(N,c)$ satisfies:
--
--   1. every vertex $v$ has some $u\in N$ with $d(v,u)\le r$;
--   2. distinct $u,w\in N$ satisfy $d(u,w)>r$;
--   3. $|N|\le\max\!\big(1,\;2M/r\big)$;
--   4. $c\le n\cdot\max\!\big(1,\;2M/r\big)$.
--
--   **Formalization Note** The procedure is the same `List.foldl` as in `greedy_r_net`, run on `List.finRange n`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.1, r-net size and greedy computation (p.5); Section 9.4 (p.42)

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem greedy_net_queries {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) (r : ℝ) (hr : 0 < r) :
    let res := (List.finRange n).foldl (fun (p : Finset (Fin n) × ℕ) v =>
      (if ∀ u ∈ p.1, r < d v u then insert v p.1 else p.1, p.2 + p.1.card)) (∅, 0)
    (∀ v, ∃ u ∈ res.1, d v u ≤ r) ∧ (∀ u ∈ res.1, ∀ w ∈ res.1, u ≠ w → r < d u w) ∧
    (res.1.card : ℝ) ≤ max 1 (2 * DoublingMST.mstWeight d / r) ∧
    (res.2 : ℝ) ≤ n * max 1 (2 * DoublingMST.mstWeight d / r) := by sorry

end MetricTSPSublinear
