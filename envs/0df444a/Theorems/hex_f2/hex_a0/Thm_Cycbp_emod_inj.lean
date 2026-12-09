-- Prove2me | Theorems.hex_f2.hex_a0.Thm_Cycbp_emod_inj
-- name    : Cycbp.emod_inj
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:55:41.279772+00:00
-- url     : https://prove2.me/theorems/f2a04d43-cdb8-5171-b0ef-bf5485c55aa7
-- title:
--   Reduction mod $k$ is injective on a window of $k$ consecutive integers
-- statement:
--   Let $k>0$ be a natural number and let $\mathrm{lo},x,y$ be integers with
--   $$\mathrm{lo}\le x<\mathrm{lo}+k,\qquad \mathrm{lo}\le y<\mathrm{lo}+k.$$
--   If $x\equiv y\pmod k$ (that is, $x \bmod k=y \bmod k$ with the nonnegative remainder), then $x=y$.
--
--   Writing $c_x$ for the vertex $x\bmod k$ of a graph on $\{0,\dots,k-1\}$, this says that $x\mapsto c_x$ is injective on any window of $k$ consecutive integers. It is used to turn certificates written in integer coordinates (lists of blocks lying in one window) into genuine paths of distinct vertices. Block lists encode *certificates*: runs of consecutive cycle vertices joined by jumps, which, when they form a Hamiltonian path of the current graph, show that its two ends are joined in the next round of the $C_k$-process. This is the basic tool for producing new edges in the analysis of the graph $J(k,j)$ (a $k$-cycle with one chord), which leads to the chord theorem, a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Coord

variable {k : ℕ}

theorem emod_inj (hk : 0 < k) {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y)
    (hy1 : y < lo + k) (h : x % k = y % k) : x = y := by sorry

end Coord

namespace Blk

end Blk

end Cycbp
