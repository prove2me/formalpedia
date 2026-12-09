-- Prove2me | Theorems.hex_eb.hex_8d.Thm_Cycbp_lol_slow_pair
-- name    : Cycbp.lol_slow_pair
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:36:27.182821+00:00
-- url     : https://prove2.me/theorems/eb8d30db-7cc5-533b-8948-dd9942626d40
-- title:
--   The slow pair of the lollipop: vertices $(k-1)/2$ and $(k+3)/2$ are not adjacent within $(k-1)/2$ rounds
-- statement:
--   Let $k\ge 5$ and let $L_k$ (the *lollipop*) be the graph on vertex set $\{0,1,\dots,k-1\}$ whose edges are $\{i,i+1\}$ for $0\le i\le k-2$ together with the chord $\{0,2\}$. Assume $k$ is odd, and consider the $C_k$-bootstrap process $G_0=L_k$, where $G_{i+1}$ adds to $G_i$ every pair $xy$, $x\neq y$, joined in $G_i$ by a path on exactly $k$ vertices. Then for every $j\le (k-1)/2$,
--
--   $$\Big\{\tfrac{k+1}{2}-1,\ \tfrac{k+1}{2}+1\Big\}\notin E(G_j).$$
--
--   It is part of the Lean analysis of the lollipop $L_k$, which shows that for odd $k\ge5$ the $C_k$-process on $L_k$ fills in the complete graph but needs at least $(k+1)/2$ rounds; this gives the lower bound $M_{C_k}(n)\ge (k+1)/2$ for $n\ge k$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_slow_pair {k : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    ∀ j, j ≤ (k - 1) / 2 →
      ¬ (proc k (lollipop k) j).Adj ⟨(k + 1) / 2 - 1, by omega⟩ ⟨(k + 1) / 2 + 1, by omega⟩ := by sorry

end Cycbp
