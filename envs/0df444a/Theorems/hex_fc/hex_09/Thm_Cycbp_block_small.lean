-- Prove2me | Theorems.hex_fc.hex_09.Thm_Cycbp_block_small
-- name    : Cycbp.block_small
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:33:50.814475+00:00
-- url     : https://prove2.me/theorems/fc091ffe-0e77-5b78-84fe-b25a20bf602a
-- title:
--   Small differences are edges of $P_n^i$
-- statement:
--   Let $k \ge 5$ be odd and $n \ge 2(k-1)$. Here $P_n$ is the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$, and $P_n^i$ (`Cycbp.PP k n i`) is the graph obtained after $i$ rounds of the $C_k$-bootstrap process started from $P_n$; one round adds, simultaneously, every pair of distinct vertices joined by a simple path on exactly $k$ vertices.
--
--   For every $i \ge 2$ and all vertices $x < y$ in $\{0, \dots, n-1\}$ with
--
--   $$
--   y - x \le 2(k-1)\cdot(k-1)^{i-2},
--   $$
--
--   the pair $xy$ is an edge of $P_n^i$.
--
--   This is the second building block (alongside sums of elements of $S_2$) used to show that every pair allowed by the semigroup condition is joined in round $i$. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem block_small {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n), x.val < y.val →
      y.val - x.val ≤ 2 * (k - 1) * (k - 1) ^ (i - 2) → (PP k n i).Adj x y := by sorry

end Cycbp
