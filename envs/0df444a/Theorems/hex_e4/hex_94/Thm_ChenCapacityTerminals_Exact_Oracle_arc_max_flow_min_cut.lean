-- Prove2me | Theorems.hex_e4.hex_94.Thm_ChenCapacityTerminals_Exact_Oracle_arc_max_flow_min_cut
-- name    : ChenCapacityTerminals.Exact.Oracle.arc_max_flow_min_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:37:26.271466+00:00
-- url     : https://prove2.me/theorems/e4945ac2-fc01-5bd5-864a-4f75fdad30f7
-- title:
--   Max-flow/min-cut for arc-indexed flows on mission multigraphs
-- statement:
--   This is the max-flow/min-cut duality that the source invokes throughout ("By max-flow/min-cut, $P_d$ and $r$ can simultaneously deliver ..."; "Failure to saturate all these arcs is equivalent by max-flow/min-cut to a set $X$ ..."). Here it is stated for the mission's general directed multigraphs with arc-indexed flows, so parallel and antiparallel arc records stay distinct.
--
--   Let $G$ be a valid directed multigraph on $V$ with arc records $e_0,\dots,e_{m-1}$ and capacities $c_i\ge0$, and let $s\ne t$ be vertices of $V$. A feasible $s$-$t$ flow is a vector $x$ such that:
--   1. $0\le x_i\le c_i$;
--   2. its divergence (outflow minus inflow) vanishes at every vertex of $V\setminus\{s,t\}$.
--
--   Its value is its divergence at $s$. Then there is a number $\lambda$ that is simultaneously
--   $$
--   \lambda=\max_{x\ \text{feasible}}\operatorname{div}_x(s)=\min_{Y\ \text{an } s\text{-}t\text{ sink side}} f(Y),
--   $$
--   where both the maximum and the minimum are attained.
--
--   **Formalization Note.** The divergence is the mission's `divergence`, sink sides are `PairSide G s t`, and attainment is expressed with `IsGreatest` and `IsLeast`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1 ('By max-flow/min-cut, P_d and r can simultaneously deliver ...') and Corollary 2.4 proof ('equivalent by max-flow/min-cut to a set X ...'); max-flow/min-cut theorem (Ford-Fulkerson).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem arc_max_flow_min_cut (G : Network) (hV : G.Valid) (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices)
    (hst : s ≠ t) :
    -- the maximum value of an arc-indexed s-t flow equals the minimum s-t cut value
    ∃ val : ℝ,
      IsGreatest {x : ℝ | ∃ flow : ℕ → ℝ,
        (∀ i < G.arcs.length, 0 ≤ flow i ∧ flow i ≤ G.arcs[i]!.capacity) ∧
        (∀ v ∈ G.vertices, v ≠ s → v ≠ t → divergence G flow v = 0) ∧
        divergence G flow s = x} val ∧
      IsLeast {c : ℝ | ∃ Y, PairSide G s t Y ∧ cut G Y = c} val := by sorry

end ChenCapacityTerminals.Exact.Oracle
