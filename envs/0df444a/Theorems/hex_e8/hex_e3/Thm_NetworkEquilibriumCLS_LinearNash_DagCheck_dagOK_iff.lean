-- Prove2me | Theorems.hex_e8.hex_e3.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_dagOK_iff
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.dagOK_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:10.872079+00:00
-- url     : https://prove2.me/theorems/e8e33fa5-7097-5a61-bb98-3d916c8e5bc2
-- title:
--   The rank test decides acyclicity
-- statement:
--   For every network game $G$, the rank test accepts $\mathrm{dataOf}(G)$ if and only if $G$ is acyclic, i.e. there is an order $o$ on the vertices with $o(t_e)<o(h_e)$ for every edge $e$. The test runs $V^2$ rounds of the longest-path relaxation
--   $$r(v)\leftarrow\max\Big(r(v),\max_{e:\,h_e=v} r(t_e)+1\Big)$$
--   from $r\equiv0$ and checks $r(t_e)<r(h_e)$ for every edge.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem dagOK_iff (G : Network) : dagOK (dataOf G) = true ↔ NetworkDAG G := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
