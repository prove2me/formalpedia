-- Prove2me | Theorems.hex_e0.hex_b0.Thm_Cycbp_main_even
-- name    : Cycbp.main_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:10:13.288679+00:00
-- url     : https://prove2.me/theorems/e0b0eea4-4463-5af4-bbd1-ecd6ebbf18cc
-- title:
--   The formula, with $r(n,k)$ as a least exponent
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Here $r(n,k)$ is the least natural number $\rho$ with $2n + k^2 - 5k \le (k-1)^{\rho}$, that is $\lceil \log_{k-1}(2n + k^2 - 5k) \rceil$. For every even $k \ge 6$ and every $n \ge k$: $M_{C_k}(n) = \max(k/2 + 1,\ r(n,k))$.
-- source:
--   No published source: this is a new result. Statement 16 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem main_even (k n : ℕ) (heven : Even k) (hk : 6 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max (k / 2 + 1) (rE n k) := by sorry

end Cycbp
