-- Prove2me | Theorems.hex_eb.hex_6c.Thm_TCS500_Atlas_TCS4376
-- name    : TCS500.Atlas.TCS4376
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:55.499995+00:00
-- url     : https://prove2.me/theorems/eb6ca652-925d-5dea-8239-14d4aad4f01d
-- title:
--   Planar graphs from local neighborhoods (TCS-4376)
-- statement:
--   For every real $\varepsilon>0$, does there exist a positive integer $D=D(\varepsilon)$ such that, for every integer $n\ge1$ and every pair of finite simple planar graphs $G,H$ on $n$ vertices, equality of their multisets of rooted radius-$D$ neighborhoods implies
--
--   $$
--   \min_{\phi:V(G)\cong V(H)}\left|\phi(E(G))\mathbin{\triangle}E(H)\right|\le\varepsilon n?
--   $$
--
--    The minimum is over all vertex bijections, and $\triangle$ denotes symmetric difference of edge sets. There is no maximum-degree bound; the radius may depend only on $\varepsilon$.
--
--   A finite simple undirected graph is a finite vertex set $V$ and a set $E$ of unordered pairs of distinct vertices. Thus loops and multiple edges are excluded. A planar graph admits a drawing in the plane with distinct points for vertices and curves for edges whose interiors neither intersect one another nor meet a vertex. A drawing is not part of the data, and it is not used to compare neighborhoods. Graphs need not be connected. Their order is $n=|V|$, and the two graphs in the question have the same order.
--
--   The graph distance $\operatorname{dist}_G(u,v)$ is the minimum number of edges in a path from $u$ to $v$, with distance infinity when no path exists. The rooted radius-$D$ neighborhood $B_G(v,D)$ is the subgraph induced by $\{u\in V(G):\operatorname{dist}_G(u,v)\le D\}$, together with the distinguished root $v$. An induced subgraph retains every edge whose two endpoints belong to that set. Rooted graphs are isomorphic when a bijection of their vertices preserves edges and sends one root to the other. Vertex labels, the planar drawing, any ordering of neighbors, and edges leaving the neighborhood are not part of its rooted isomorphism type.
--
--   The multiset of radius-$D$ neighborhoods records each rooted isomorphism type with its multiplicity among the $n$ possible roots. Equality means that, for every finite rooted graph $F$, the number of vertices $v$ for which $B_G(v,D)$ is isomorphic to $F$ equals the corresponding number in $H$. Thus multiplicities matter. Although corresponding roots can be paired, their individual neighborhood isomorphisms need not agree on overlapping vertices. In particular, such a pairing is not already a global graph isomorphism. Even a radius-one neighborhood may contain arbitrarily many vertices, because degrees are unrestricted.
--
--   For a vertex bijection $\phi:V(G)\to V(H)$, define $\phi(E(G))=\{\{\phi(u),\phi(v)\}:\{u,v\}\in E(G)\}$. The symmetric difference consists of edges in exactly one of its two arguments. Its cardinality counts edge deletions plus edge additions, each at unit cost, after a free relabeling of vertices. Taking the minimum over bijections gives the edit distance to isomorphism. There are no vertex edits or isolated-vertex padding in this equal-order question. Intermediate graphs during edge editing are not required to be planar. The permitted number of edits is at most $\varepsilon n$, normalized by vertex count rather than by the number of possible edges or by a degree bound. For $n=1$ the conclusion is automatic. No algorithm for finding the bijection, a computable bound on $D$, or property-testing oracle is requested; this is a structural existence statement.
--
--   Give a complete Lean-checked proof of the displayed universal statement, or a complete Lean-checked proof of its logical negation: there exists a fixed $\varepsilon_0>0$ such that for every positive integer $D$, there are some $n\ge1$ and simple planar $n$-vertex graphs $G,H$ with identical radius-$D$ neighborhood multisets but edit distance strictly greater than $\varepsilon_0 n$. The counterexample graphs and their orders may depend on $D$; the same positive $\varepsilon_0$ must work throughout. A proof restricted to bounded maximum degree or to outerplanar graphs does not establish the assertion for all planar graphs. Equality of the set of neighborhood types without multiplicities is a different hypothesis. A radius growing with $n$ or maximum degree is insufficient. This is an exact yes/no implication, not a numerical approximation problem.
-- source:
--   TCS-4376, Planar graphs from local neighborhoods, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-4376. Babu, Jasine; Khoury, Areej; Newman, Ilan Every Property of Outerplanar Graphs is Testable, Section 2, Definitions 2.2–2.3 and oracle model, printed pp. 21:3–21:4; main theorem and abstract; Section 5, printed p. 21:15. The generic classification question and adjacent planar-local-view question are distinct. https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2016.21. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/GraphTargets.lean (TCS500.Full.D.planarLocal).

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs

theorem TCS500.Atlas.TCS4376 :
    TCS500.Full.D.planarLocal := by sorry
