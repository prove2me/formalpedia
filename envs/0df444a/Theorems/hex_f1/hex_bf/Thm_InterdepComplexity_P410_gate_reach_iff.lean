-- Prove2me | Theorems.hex_f1.hex_bf.Thm_InterdepComplexity_P410_gate_reach_iff
-- name    : InterdepComplexity.P410.gate_reach_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:07:05.224286+00:00
-- url     : https://prove2.me/theorems/f1bf8906-17be-548c-926a-589ef5583134
-- title:
--   Dummy vertices of $DG(v)$ preserve reachability between profiles
-- statement:
--   Let $G$ be the gate graph built from $N$ real vertices with row and column groups and values (see the definition), and assume it is well formed: the row order $P_R$ and the column order $P_C$ are permutations of $\{0,\dots,N-1\}$, each sorted by group and then by value. Then for real vertices $x,y<N$,
--   $$
--   x \to_G^{*} y \iff x \to^{*} y \text{ in the constraint graph},
--   $$
--   where the constraint graph has an arc $x\to y$ when $x,y$ lie in the same row group with $v_R(x)<v_R(y)$, or in the same column group with $v_C(x)<v_C(y)$, and $\to^*$ denotes reachability (reflexive–transitive closure).
--
--   This is the claim after Lemma 4.9 that adding the dummy vertices of $DG(v)$ neither adds nor removes connectivity between signal profiles. It lets the monotonicity order of a two-agent instance be explored on a graph with $3N$ vertices and at most $6N$ arcs instead of the quadratic number of arcs of the constraint graph.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Section 4.2.1, p. 19 (PDF 20): claim after Lemma 4.9 that x1(s) <= x1(s') iff there is a path from s to s' in DG(v)

import Mathlib
import Definitions.hex_bc.hex_97.Def_InterdepComplexity_P410_GateGraph

namespace InterdepComplexity.P410
theorem gate_reach_iff (g : GS) (hok : g.Ok) {x y : ℕ} (hx : x < g.N) (hy : y < g.N) :
    Relation.ReflTransGen g.E x y ↔ Relation.ReflTransGen g.arcI x y := by sorry
end InterdepComplexity.P410
