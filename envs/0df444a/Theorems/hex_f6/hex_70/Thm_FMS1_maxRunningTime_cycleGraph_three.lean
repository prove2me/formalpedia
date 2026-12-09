-- Prove2me | Theorems.hex_f6.hex_70.Thm_FMS1_maxRunningTime_cycleGraph_three
-- name    : FMS1.maxRunningTime_cycleGraph_three
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:40:27.825401+00:00
-- url     : https://prove2.me/theorems/f6709bd9-84a2-50bf-b899-824ca9f0411e
-- title:
--   Theorem 1.2 for $k=3$: $M_{C_3}(n)=\lceil\log_2(n-1)\rceil$ for large $n$
-- statement:
--   Let $k=3$, so that $C_3$ is the triangle. For $n\ge 0$, $M_{C_3}(n)$ denotes the maximum running time of the $C_3$-bootstrap percolation process over all starting graphs on $n$ vertices (`FMS1.maxRunningTime (cycleGraph 3) n`): the maximum, over all simple graphs $G$ on the vertex set $\{0,1,\dots,n-1\}$, of the running time $\tau_{C_3}(G)$, the least $t\ge 0$ with $G_t=G_{t+1}$. Here $(G_i)_{i\ge0}$ is the $C_3$-process of the paper: $G_0=G$, and $G_{i}$ is obtained from $G_{i-1}$ by adding every pair $e$ of vertices for which the number of copies of the cycle $C_3$ (subgraphs isomorphic to $C_3$) in $G_{i-1}+e$ is strictly larger than in $G_{i-1}$.
--
--   Then there is $N\in\mathbb N$ such that for every $n\ge N$,
--
--   $$
--   M_{C_3}(n) = \left\lceil \log_{3-1}\!\left(n + 3^2 - 4\cdot 3 + 2\right) \right\rceil = \left\lceil \log_2 (n-1) \right\rceil ,
--   $$
--
--   where $\log_2$ is the real logarithm to base $2$ and $\lceil\cdot\rceil$ is the integer ceiling (the equality is between integers). The Lean statement writes the formula of the odd case of Theorem 1.2 literally with $k=3$; the simplified form on the right is the same expression.
--
--   This is the case $k=3$ of Theorem 1.2 of Fabian, Morris and Szabó, "Slow graph bootstrap percolation I: Cycles", which the paper also recalls as a folklore fact. Together with the case of odd $k\ge 5$ and the case of even $k$ it gives the full theorem.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_41.hex_e0.Def_FMS1_MaxRunningTime
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace FMS1

open SimpleGraph

theorem maxRunningTime_cycleGraph_three :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph 3) n : ℤ) =
        ⌈Real.logb (((3 : ℕ) : ℝ) - 1)
          ((n : ℝ) + ((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 2)⌉ := by sorry

end FMS1
