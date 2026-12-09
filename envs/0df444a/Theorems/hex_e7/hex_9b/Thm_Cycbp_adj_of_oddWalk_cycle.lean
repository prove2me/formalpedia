-- Prove2me | Theorems.hex_e7.hex_9b.Thm_Cycbp_adj_of_oddWalk_cycle
-- name    : Cycbp.adj_of_oddWalk_cycle
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:48:08.287208+00:00
-- url     : https://prove2.me/theorems/e79b255a-ba79-5e29-a1d1-2139a42f01e6
-- title:
--   Final graph of a connected graph with a $k$-cycle: odd-walk pairs are adjacent by time $|V|^2$ (even $k$)
-- statement:
--   Let $k\ge 4$ be even and let $H$ be a connected graph on a finite vertex set $V$ with $|V|\ge k+1$. Here the $C_k$-bootstrap process is the following: from a graph $G$ one round produces the graph $G'$ in which two vertices $x,y$ are adjacent if they are adjacent in $G$, or if $x\neq y$ and $G$ contains a path on exactly $k$ vertices (that is, $k-1$ edges) from $x$ to $y$, so that adding $xy$ closes a copy of $C_k$. Write $G_i$ for the graph after $i$ rounds, with $G_0=G$ (`Cycbp.proc k G i`).
--
--   Assume $H$ contains a $k$-cycle, given as follows: vertices $f(0),f(1),\dots,f(k-1)$ are distinct, consecutive ones are adjacent, $f(0)=a$, $f(k-1)=b$ (so they form a path on $k$ vertices from $a$ to $b$, `Cycbp.IsPathFn H k f a b`), and $a$ is adjacent to $b$. Let $x\ne y$ be vertices joined in $H$ by a walk of odd length. Then
--
--   $$
--   xy\in E\bigl(H_{|V|^2}\bigr).
--   $$
--
--   In other words, by time $|V|^2$ the graph is complete if $H$ is not bipartite, and contains every pair of vertices from opposite colour classes if $H$ is bipartite.
--
--   In the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó this plays the role of the even case of their Lemma 3.5, with an explicit time. It is used for pairs at short distance in the even-$k$ upper bound.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem adj_of_oddWalk_cycle {V : Type u} [Fintype V] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {H : SimpleGraph V} (hconn : H.Connected) (hcard : k + 1 ≤ Fintype.card V)
    {f : ℕ → V} {a b : V} (hf : IsPathFn H k f a b) (hab : H.Adj a b)
    {x y : V} (hxy : x ≠ y) (w : H.Walk x y) (hw : Odd w.length) :
    (proc k H (Fintype.card V ^ 2)).Adj x y := by sorry

end Cycbp
