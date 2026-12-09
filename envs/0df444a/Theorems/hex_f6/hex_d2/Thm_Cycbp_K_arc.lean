-- Prove2me | Theorems.hex_f6.hex_d2.Thm_Cycbp_K_arc
-- name    : Cycbp.K_arc
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:01:33.373994+00:00
-- url     : https://prove2.me/theorems/f6d22ff7-f600-543b-869b-e42abd611508
-- title:
--   Step K: every pair of $I_g$ except its endpoints is an edge of $J_{g+1}$
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   For a natural number $i$ let $I_i=\{x\in\mathbb Z:\ -i\le x\le j+i\}$ (an arc of the cycle around the chord, in integer coordinates). Call a pair of integers $x,y$ *bichromatic* (`Cycbp.BicP j x y`) if either $x,y$ lie on the same side of $j/2$ (both $2x<j,\,2y<j$, or both $2x>j,\,2y>j$) and $x+y$ is odd, or they lie on opposite sides ($2x<j<2y$ or $2y<j<2x$) and $x+y+j$ is even. Equivalently: colour $c_x$ by $x \bmod 2$ if $2x<j$ and by $(x-j+1)\bmod 2$ if $2x>j$ (leaving it uncoloured if $2x=j$); the pair is bichromatic when both are coloured with different colours. The invariant $\mathrm{Hub}(g)$ (`Cycbp.HoldsHub k j g`) asserts that the following pairs $c_xc_y$ are edges of $J_g$: (a) every pair $\{g,\,y\}$ with $y\in I_g$, $y\ne g$; (b) every bichromatic pair $\{x,y\}$ with $x,y\in I_g$, other than $\{g-1,\,g+1\}$, $\{-g+1,\,j+g-1\}$ and $\{-g,\,j+g\}$.
--
--   Let $k\ge5$, let $g\ge2$, let $j=2g$ with $2j+1\le k$, and assume $\mathrm{Hub}(g)$ holds in $J_g$. Then for all integers $x\ne y$ with $-g\le x\le j+g$ and $-g\le y\le j+g$, other than $(x,y)=(-g,\,j+g)$ and $(x,y)=(j+g,\,-g)$,
--   $$c_x c_y\in E(J_{g+1}).$$
--
--   It collects the edges produced by Step K (from $\mathrm{Hub}(g)$, even $j=2g\ge4$) inside the arc $I_g$. It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

section StepK

variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))

include hk5 hg2 hj hjh H

theorem K_arc {x y : ℤ} (hx0 : -(g : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + g) (hy0 : -(g : ℤ) ≤ y)
    (hy1 : y ≤ (j : ℤ) + g) (hxy : x ≠ y) (n1 : ¬ (x = -(g : ℤ) ∧ y = (j : ℤ) + g))
    (n2 : ¬ (y = -(g : ℤ) ∧ x = (j : ℤ) + g)) :
    (JJ k j (g + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by sorry

end StepK

end Cycbp
