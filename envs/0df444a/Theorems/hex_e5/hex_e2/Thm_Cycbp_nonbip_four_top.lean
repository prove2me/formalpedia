-- Prove2me | Theorems.hex_e5.hex_e2.Thm_Cycbp_nonbip_four_top
-- name    : Cycbp.nonbip_four_top
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:19:11.747416+00:00
-- url     : https://prove2.me/theorems/e5e235e9-1b81-5e0b-b7dd-92454672f80b
-- title:
--   Connected non-bipartite graphs are complete after $\lceil \log_3(2m-4) \rceil$ rounds
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $G$ be a connected non-bipartite graph on $m$ vertices and $\rho = \lceil \log_3(2m-4) \rceil$. Then $G_\rho$ is the complete graph.
-- source:
--   No published source: this is a new result. Statement 8 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

theorem nonbip_four_top {V : Type u} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) : proc 4 G (Nat.clog 3 (2 * Fintype.card V - 4)) = ⊤ := by sorry

end Cycbp
