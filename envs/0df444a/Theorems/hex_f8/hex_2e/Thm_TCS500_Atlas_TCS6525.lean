-- Prove2me | Theorems.hex_f8.hex_2e.Thm_TCS500_Atlas_TCS6525
-- name    : TCS500.Atlas.TCS6525
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:11.75352+00:00
-- url     : https://prove2.me/theorems/f82e74b0-bf60-5722-8810-d79b6efe48b1
-- title:
--   Gupta–Newman–Rabinovich–Sinclair conjecture (TCS-6525)
-- statement:
--   Is the following proposition true? For every finite simple graph $H$, there exists a real constant $C_H\ge1$ such that, for every nonempty finite connected simple undirected graph $G=(V,E)$ with no $H$ minor and every edge-length function $w:E\to\mathbb R_{>0}$, there exist an integer $m\ge1$ and a map $f:V\to\mathbb R^m$ satisfying
--
--
--   $$
--
--   d_{G,w}(u,v)\le
--   \sum_{j=1}^{m}|f(u)_j-f(v)_j|
--   \le C_H\,d_{G,w}(u,v)
--   \qquad\text{for every }u,v\in V?
--
--   $$
--
--
--   The constant may depend only on $H$. The dimension and map may depend on the whole weighted graph, with no bound on dimension or on the time needed to construct them.
--
--   A finite simple undirected graph consists of a finite vertex set and a set of unordered pairs of distinct vertices, called edges. Connected means every pair of vertices is joined by a path. A graph $H$ is a minor of $G$ if deleting vertices or edges and contracting edges, followed by removal of loops and duplicate edges, can produce a graph isomorphic to $H$. Exclusion concerns the underlying unweighted graph.
--
--   The length of a path is the sum of its edge lengths. The shortest-path distance $d_{G,w}(u,v)$ is the minimum length of a path from $u$ to $v$, and $d_{G,w}(u,u)=0$. Positivity and finiteness make this a finite metric. A one-vertex graph is allowed and satisfies the target trivially.
--
--   The target space is finite-dimensional $\ell_1^m$: the vector space $\mathbb R^m$ with distance $\|a-b\|_1=\sum_{j=1}^m|a_j-b_j|$. The first inequality fixes a noncontracting normalization, and the second allows expansion by at most $C_H$. Allowing an arbitrary common scaling factor instead gives the same distortion notion.
--
--   All edge lengths are arbitrary positive real numbers. Neither graph size nor the ratio of the largest to the smallest edge length may affect $C_H$. There is no requirement that the graph or its lengths be efficiently encoded, since this is a mathematical existence question. All pairs must satisfy the inequalities simultaneously for the same map.
--
--   The source also allows zero edge lengths and hence zero distances between different vertices. That convention is equivalent for this conjecture: contract each component of zero-length edges, retain the shortest parallel edge when necessary, and map the original vertices through this quotient. The quotient is still a minor of the original graph. The positive-length statement above avoids treating distinct points at distance zero as a metric space.
--
--   No Euclidean target, restriction to selected terminals, average-distance guarantee, or transformation of the distances by a power is part of this statement. Here a terminal, when used in the context, simply means a selected vertex whose distances must be preserved.
--
--   Supply a complete mathematically correct proof checked in Lean of the displayed proposition or its logical negation. A positive answer must obtain a finite constant for every fixed excluded minor, uniformly over all weighted graphs in that class and all vertex pairs. It need not determine the best constant or construct the embeddings efficiently. A negative answer must give one fixed graph $H$ such that for every real $C\ge1$, some finite connected positively weighted $H$-minor-free graph admits no map into any finite-dimensional $\ell_1$ space satisfying both inequalities with factor $C$. Failure at one fixed distortion value is insufficient if a larger uniform value remains possible. This binary existence claim has no additive numerical tolerance.
-- source:
--   TCS-6525, Gupta–Newman–Rabinovich–Sinclair conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6525. Anupam Gupta; Ilan Newman; Yuri Rabinovich; Alistair Sinclair Cuts, Trees and \(\ell_1\)-Embeddings of Graphs, Combinatorica 24(2), 233–269 (2004); author manuscript dated 22 October 2002, §§1–3, printed pp. 2–6 / PDF pp. 3–7; FOCS 1999 precursor https://people.eecs.berkeley.edu/~sinclair/cuts.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Complexes.lean (Atlas500.B.tcs6525).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS6525 :
    Atlas500.B.tcs6525 := by sorry
