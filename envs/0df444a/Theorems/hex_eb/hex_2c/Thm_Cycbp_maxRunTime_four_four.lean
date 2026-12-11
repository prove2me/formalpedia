-- Prove2me | Theorems.hex_eb.hex_2c.Thm_Cycbp_maxRunTime_four_four
-- name    : Cycbp.maxRunTime_four_four
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:19:42.480605+00:00
-- url     : https://prove2.me/theorems/eb2ceb1b-dd43-53aa-aa44-8d7e1c219b1a
-- title:
--   $M_{C_4}(4) = 1$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. $M_{C_4}(4) = 1$.
-- source:
--   No published source: this is a new result. Statement 12 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

theorem maxRunTime_four_four : maxRunTime 4 4 = 1 := by sorry

end Cycbp
