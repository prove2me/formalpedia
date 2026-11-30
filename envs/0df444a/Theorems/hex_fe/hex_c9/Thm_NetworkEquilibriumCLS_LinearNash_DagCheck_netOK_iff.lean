-- Prove2me | Theorems.hex_fe.hex_c9.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_netOK_iff
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.netOK_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:33:17.692085+00:00
-- url     : https://prove2.me/theorems/fec9bdcb-2033-5590-8086-8b1769aa5a22
-- title:
--   The network tests decide validity, acyclicity and simplicity
-- statement:
--   Let $G$ be a network congestion game with at least one vertex and at least one player. The network test of the checker (nonnegative coefficients, no parallel edges, the longest-path rank test for acyclicity, Bellman–Ford reachability of every sink from its source) accepts $\mathrm{dataOf}(G)$ if and only if
--
--   1. $G$ is valid (positive numbers of players and vertices, $\alpha_e\ge 0$ for every edge, and every player has an $s_i$–$t_i$ path),
--   2. $G$ is acyclic (there is a topological order), and
--   3. $G$ has no parallel edges.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem netOK_iff (G : Network) (hV : 0 < G.vertices) (hP : 0 < G.players) :
    netOK (dataOf G) = true ↔ NetworkValid G ∧ NetworkDAG G ∧ NetworkSimple G := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
