-- Prove2me | Theorems.hex_e7.hex_19.Thm_Cycbp_bounded_host_even
-- name    : Cycbp.bounded_host_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:09:33.041841+00:00
-- url     : https://prove2.me/theorems/e719ad58-16aa-5a31-89a9-077eb3abace8
-- title:
--   Connected graphs of bounded order
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 6$ be even and let $\rho \ge 3$ be an integer, with $\rho \ge \max(\lfloor k/4 \rfloor + 2,\ \lceil \lfloor k/4 \rfloor / 2 \rceil + 3)$ if $k \ge 8$. Let $G$ be a connected graph that contains a path on $k$ vertices and whose number of vertices $n$ satisfies $k + 1 \le n \le D_\rho + 1$, where $D_\rho = (k-1)^{\rho-2} \cdot \tfrac{(k-1)^2 + 4(k-1) - 3}{2}$. Then (i) for every proper 2-colouring of $G$, every two vertices of different colours are adjacent in $G_\rho$; (ii) if $G$ is not bipartite, $G_{\rho+1}$ is complete.
-- source:
--   No published source: this is a new result. Statement 11 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem bounded_host_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {H : SimpleGraph V}
    (hconn : H.Connected) {R : ℕ → V} {a b : V} (hR : IsPathFn H k R a b) {ρ : ℕ} (hρ3 : 3 ≤ ρ)
    (hρ : 8 ≤ k → max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ ρ)
    (hcard : k + 1 ≤ Fintype.card V)
    (hcard' : Fintype.card V ≤ (k - 1) ^ (ρ - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2) + 1) :
    (∀ c : H.Coloring Bool, ∀ x y, c x ≠ c y → (proc k H ρ).Adj x y) ∧
      (¬ H.Colorable 2 → proc k H (ρ + 1) = ⊤) := by sorry

end Cycbp
