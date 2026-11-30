-- Prove2me | Theorems.hex_dd.hex_64.Thm_ChenCapacityTerminals_Exact_AppB_heavy_path_cut_network
-- name    : ChenCapacityTerminals.Exact.AppB.heavy_path_cut_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:40.910135+00:00
-- url     : https://prove2.me/theorems/dd64c105-ff94-4423-84c0-52614e4d3998
-- title:
--   A sink side containing a vertex reached from $r$ by $H$-arcs pays at least $H$
-- statement:
--   This is the exclusion principle of Appendices A and B of the source, on the mission's networks. Appendix B states: "A rooted side of cost at most $L$ cannot contain a vertex reached from $r$ by a path of $H$-arcs. This excludes the guards, each $p,q,o_i$ and each bridge leaf." Appendix A uses the same principle: "A rooted side containing an anchor, guard or filler, or splitting a cluster or pair, pays at least $B$."
--
--   Let $G$ be a valid directed network with nonnegative capacities, let $r$ be a root, and let $X$ be a vertex set with $r\notin X$. Suppose some $v\in X$ is reachable from $r$ along a path whose arcs all have capacity at least $H$. Then
--   $$
--   f(X)\ \ge\ H .
--   $$
--
--   **Formalization Note.** The path is `Relation.ReflTransGen` of the relation "some arc record from $x$ to $y$ has capacity at least $H$", and $f$ is the mission's `cut`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1, 'The optimal cut': 'A rooted side of cost at most L cannot contain a vertex reached from r by a path of H-arcs'; Appendix A, proof of Proposition A.1, 'Unique optimum'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.AppB

theorem heavy_path_cut_network (G : Network) (hV : G.Valid) (r : ℕ) (H : ℝ) (X : Finset ℕ) (hr : r ∉ X)
    (v : ℕ) (hv : v ∈ X)
    -- v is reached from r along arcs of capacity at least H
    (hpath : Relation.ReflTransGen
      (fun x y => ∃ e ∈ G.arcs, e.tail = x ∧ e.head = y ∧ H ≤ e.capacity) r v) :
    -- then the sink side X pays at least H
    H ≤ cut G X := by sorry

end ChenCapacityTerminals.Exact.AppB
