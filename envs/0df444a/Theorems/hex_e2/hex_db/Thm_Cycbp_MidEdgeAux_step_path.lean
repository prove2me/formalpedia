-- Prove2me | Theorems.hex_e2.hex_db.Thm_Cycbp_MidEdgeAux_step_path
-- name    : Cycbp.MidEdgeAux.step_path
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:50:56.769693+00:00
-- url     : https://prove2.me/theorems/e2db28b9-ab0b-5679-a70f-006eda61429f
-- title:
--   Inductive step for the mid-edges of a fold walk
-- statement:
--   Let $k\ge 4$ with $k=2S+2$ for some $S\in\mathbb N$. Let $G$ be a simple graph on a vertex type $V$, and $L,c\in\mathbb N$. Let $u$ be a *fold walk* of length $L$ with fold index $c$ (`FoldWalk G u L c`): a map $u:\mathbb N\to V$, written $u_p=u(p)$, such that $u_pu_{p+1}$ is an edge of $G$ for every $p<L$, and such that repetitions occur only at positions symmetric about the fold edge $u_cu_{c+1}$, that is, whenever $0\le p<q\le L$ and $u_p=u_q$ we have $p+q=2c+1$. For $j\in\mathbb N$ write $G_j$ for the graph after $j$ rounds of the $C_k$-bootstrap process started at $G$ (`Cycbp.proc k G j`): $G_0=G$, and $G_{j+1}$ consists of the edges of $G_j$ together with every pair $xy$, $x\neq y$, such that $G_j$ contains a path on exactly $k$ vertices from $x$ to $y$ (so that adding $xy$ completes a copy of $C_k$). Let $i\ge 1$ and $h_0\in\mathbb N$, and let $(e,e_2)$ be either $(0,k-1)$ or $(k-1,0)$. Put $J=h_0+S(k-1)^i$ and assume
--
--   1. $e+J\le c$ and $c+e_2+J\le L$;
--   2. $u_{c-e-h_0}\,u_{c+e_2+h_0}\in E(G_i)$.
--
--   Then
--
--   $$u_{c-e-J}\,u_{c+e_2+J}\in E(G_{i+1}),\qquad J=h_0+S(k-1)^i.$$
--
--   **Role.** This is the induction step in the proof that certain pairs of positions on opposite arms of a fold walk, symmetric about the fold up to a shift of $k-1$, become adjacent (the mid-edges). It serves the long-walk case of the even-case upper bound for non-bipartite graphs in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

namespace MidEdgeAux

variable {V : Type u} {G : SimpleGraph V} {k : ℕ} {u : ℕ → V} {L c : ℕ}

theorem step_path (hk : 4 ≤ k) (hf : FoldWalk G u L c) {i : ℕ} {S : ℕ}
    (hkS : k = 2 * S + 2) (h0 e e2 : ℕ) (hee : (e = 0 ∧ e2 = k - 1) ∨ (e = k - 1 ∧ e2 = 0))
    (hi : 1 ≤ i)
    (hroomL : e + (h0 + S * (k - 1) ^ i) ≤ c) (hroomR : c + e2 + (h0 + S * (k - 1) ^ i) ≤ L)
    (hcross : (proc k G i).Adj (u (c - e - h0)) (u (c + e2 + h0))) :
    (proc k G (i + 1)).Adj (u (c - e - (h0 + S * (k - 1) ^ i)))
      (u (c + e2 + (h0 + S * (k - 1) ^ i))) := by sorry

end MidEdgeAux

end Cycbp
