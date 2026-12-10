-- Prove2me | Theorems.hex_fa.hex_ca.Thm_Cycbp_lemmaC
-- name    : Cycbp.lemmaC
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:00:54.122291+00:00
-- url     : https://prove2.me/theorems/facadd6d-081c-5594-a959-790278c99790
-- title:
--   The lollipop $L_k$ percolates and runs for at least $\tfrac{k+1}{2}$ rounds (Proposition 3.4)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 5$ be odd, and let $L_k$ be the graph on $\{0, \dots, k-1\}$ consisting of the path $0, 1, \dots, k-1$ and the edge $\{0, 2\}$. Then the graph after $k+1$ rounds of the $C_k$-process started at $L_k$ is complete, and $\tau(L_k) \ge \tfrac{k+1}{2}$. The paper's Proposition 3.4 states $\tau(L_k) = \tfrac{k+1}{2}$; the upper bound is the separate statement for graphs on $k$ vertices (Proposition 3.3).
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 3.4 (The lollipop), Proposition 3.4.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lemmaC {k : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) :
    proc k (lollipop k) (k + 1) = ⊤ ∧ (k + 1) / 2 ≤ runTime k (lollipop k) := by sorry

end Cycbp
