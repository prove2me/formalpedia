-- Prove2me | Theorems.hex_de.hex_f8.Thm_Cycbp_lol_mid
-- name    : Cycbp.lol_mid
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:36:14.620839+00:00
-- url     : https://prove2.me/theorems/def83dc9-de92-596f-9a84-82dd14f3f459
-- title:
--   In the $C_k$-process on the lollipop, middle vertices keep exactly their two path neighbours
-- statement:
--   Let $k\ge 5$ and let $L_k$ (the *lollipop*) be the graph on vertex set $\{0,1,\dots,k-1\}$ whose edges are $\{i,i+1\}$ for $0\le i\le k-2$ together with the chord $\{0,2\}$. Consider the $C_k$-bootstrap process $G_0=L_k$, where $G_{i+1}$ adds to $G_i$ every pair $xy$, $x\neq y$, joined in $G_i$ by a path on exactly $k$ vertices. Then for every $i\in\mathbb N$ and every vertex $v$ with $3+i\le v\le k-2-i$, the neighbours of $v$ in $G_{i+1}$ are exactly $v-1$ and $v+1$:
--
--   $$\forall w\in\{0,\dots,k-1\}:\quad vw\in E(G_{i+1})\iff w\in\{v-1,\,v+1\}.$$
--
--   It is part of the Lean analysis of the lollipop $L_k$, which shows that for odd $k\ge5$ the $C_k$-process on $L_k$ fills in the complete graph but needs at least $(k+1)/2$ rounds; this gives the lower bound $M_{C_k}(n)\ge (k+1)/2$ for $n\ge k$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_mid {k : ℕ} (hk : 5 ≤ k) :
    ∀ i (v : Fin k), 3 + i ≤ v.val → v.val + 2 + i ≤ k → Mid (proc k (lollipop k) (i + 1)) v := by sorry

end Cycbp
