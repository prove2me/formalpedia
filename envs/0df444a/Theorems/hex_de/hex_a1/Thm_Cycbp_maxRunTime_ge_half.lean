-- Prove2me | Theorems.hex_de.hex_a1.Thm_Cycbp_maxRunTime_ge_half
-- name    : Cycbp.maxRunTime_ge_half
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:08:30.853618+00:00
-- url     : https://prove2.me/theorems/dea127e1-eaf5-59be-91d4-83d33878152a
-- title:
--   The floor $k/2 + 1$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 6$ be even and $n \ge k$. Then $M_{C_k}(n) \ge k/2 + 1$.
-- source:
--   No published source: this is a new result. Statement 4 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

variable {k : ℕ}

theorem maxRunTime_ge_half {n : ℕ} (hk : 6 ≤ k) (hke : k % 2 = 0) (hkn : k ≤ n) :
    k / 2 + 1 ≤ maxRunTime k n := by sorry

end Cycbp
