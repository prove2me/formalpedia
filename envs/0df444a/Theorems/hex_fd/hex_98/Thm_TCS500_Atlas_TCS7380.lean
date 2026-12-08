-- Prove2me | Theorems.hex_fd.hex_98.Thm_TCS500_Atlas_TCS7380
-- name    : TCS500.Atlas.TCS7380
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:38.225563+00:00
-- url     : https://prove2.me/theorems/fd984c7c-d381-5df4-8582-a0f26c895bc5
-- title:
--   Size-bounded approximate multicommodity-flow sparsifiers (TCS-7380)
-- statement:
--   Does there exist a function $f:\{2,3,\ldots\}\times(0,1)\to\mathbb N$ such that every finite undirected capacitated graph $G$ with a labelled set $T$ of $k$ terminals admits a finite undirected capacitated graph $H$, containing the same labelled terminals and at most $f(k,\varepsilon)$ vertices, for which
--
--   $$
--   \operatorname{cong}_H(d)\le\operatorname{cong}_G(d)\le(1+\varepsilon)\operatorname{cong}_H(d)
--   $$
--
--    holds simultaneously for every nonnegative terminal demand vector $d$? Here $0<\varepsilon<1$, and new nonterminal vertices and arbitrary capacities in $H$ are permitted.
--
--   A capacitated graph has finitely many vertices, undirected edges and strictly positive finite real capacities $c_e$. Zero-capacity edges may be deleted and parallel edges combined by summing capacities. The terminals are distinct designated vertices. A demand vector assigns a nonnegative real number $d_{st}$ to each unordered pair of distinct terminals $\{s,t\}$.
--
--   For each terminal pair, assign nonnegative flow amounts to the finitely many simple paths joining the pair, so that their sum is $d_{st}$. Commodities may split across paths. The load on an edge is the sum of the assigned amounts over all paths using it, regardless of direction or commodity. The congestion of a routing is $\max_e \operatorname{load}(e)/c_e$. Define $\operatorname{cong}_G(d)$ as the infimum over all such routings; set it to infinity if some positive demand cannot be routed. Zero demand has congestion zero, including in an edgeless graph. Inequalities involving infinity use the extended nonnegative reals. Integral, unsplittable and directed flow models are not intended.
--
--   Equivalently, let $P_G$ be the set of demand vectors routable with loads at most the capacities. The requirement is $P_G\subseteq P_H\subseteq(1+\varepsilon)P_G$, where scalar multiplication multiplies every demand coordinate. This fixes the one-sided normalization of quality. A single $H$ must work for all demands; choosing a different graph after seeing $d$ is not allowed.
--
--   Size means the number of vertices, including terminals. For simple graphs it also bounds the number of edges quadratically, but no bound on the bit complexity of real capacities is required. The bound is uniform over original graph size, topology and capacity magnitudes. This is an existence question: no efficient construction algorithm or computability requirement on $f$ is added. The graph $H$ may be entirely new and need not be a minor, quotient, contraction or subgraph of $G$. Exact preservation corresponds to zero error and is outside the stated positive-error domain.
--
--   Give a complete Lean-checked proof of the existence statement, or a complete Lean-checked refutation. A negative answer must provide fixed $k$ and fixed $\varepsilon\in(0,1)$ for which no finite vertex bound works for all input graphs. Exact-sparsifier lower bounds alone, or lower bounds restricted to contraction-based sparsifiers, do not refute this statement. A positive answer must produce a graph realizing the simultaneous routing inequalities; a non-graph encoding of feasible demands does not suffice.
-- source:
--   TCS-7380, Size-bounded approximate multicommodity-flow sparsifiers, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7380. Alexandr Andoni; Anupam Gupta; Robert Krauthgamer Towards (1+ε)-Approximate Flow Sparsifiers, Introduction and §2 definitions; graph sparsifiers versus sketches and quasi-bipartite theorem. https://arxiv.org/abs/1310.3252. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Graphs.lean (AtlasA.TCS7380).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS7380 :
    AtlasA.TCS7380 := by sorry
