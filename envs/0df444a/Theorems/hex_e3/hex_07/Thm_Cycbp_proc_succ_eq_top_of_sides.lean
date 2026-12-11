-- Prove2me | Theorems.hex_e3.hex_07.Thm_Cycbp_proc_succ_eq_top_of_sides
-- name    : Cycbp.proc_succ_eq_top_of_sides
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:08:57.976179+00:00
-- url     : https://prove2.me/theorems/e307c192-c697-57ac-ae3d-06454346f302
-- title:
--   One round after the two sides are full
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 6$ be even, $H$ a graph, and $c$ a colouring of the vertices of $H$ with two colours (not assumed proper). Suppose that $H$ has a path on $k$ vertices whose consecutive vertices have different colours, that $H$ has an edge $uv$ with $c(u) = c(v)$, and that for some $\rho \ge 2$ every two vertices of different colours are adjacent in $H_\rho$. Then $H_{\rho+1}$ is complete. (Neither connectivity nor finiteness is assumed. The statement is applied with $c$ given by the two sides of a spanning tree through a $k$-path of a connected non-bipartite graph.)
-- source:
--   No published source: this is a new result. Statement 7 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ_eq_top_of_sides {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {H : SimpleGraph V}
    (c : V → Bool) {R : ℕ → V} {a b : V} (hR : IsPathFn H k R a b)
    (hRc : ∀ i, i + 1 < k → c (R i) ≠ c (R (i + 1))) {u v : V} (huv : H.Adj u v)
    (hcuv : c u = c v) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hfull : ∀ p q, c p ≠ c q → (proc k H ρ).Adj p q) : proc k H (ρ + 1) = ⊤ := by sorry

end Cycbp
