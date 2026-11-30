-- Prove2me | Theorems.hex_e8.hex_f8.Thm_ChenCapacityTerminals_Exact_Sched_reverse_flow_cut_answer
-- name    : ChenCapacityTerminals.Exact.Sched.reverse_flow_cut_answer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:39.483778+00:00
-- url     : https://prove2.me/theorems/e8f8f808-baa4-46ad-aa81-7f5de6921be0
-- title:
--   A flow-cut answer for $(G,s,t)$ is, with the complementary shore, a flow-cut answer for $(G^{\mathrm{rev}},t,s)$
-- statement:
--   This is the flow-level form of "Reversing the second result back" at the end of Section 4 of the source, where the rooted algorithm runs on both $G$ and $G^{\mathrm{rev}}$.
--
--   Let $G$ be a directed multigraph on $V$, and let $(x,X)$ be a flow-cut answer for the query $(G,s,t)$:
--   1. $x$ is an arc-indexed flow with $0\le x_i\le c_i$;
--   2. $x$ is conserved away from $s,t$;
--   3. $X$ is an $s$-$t$ sink side;
--   4. $\operatorname{div}_x(s)=f_G(X)$.
--
--   Let $G^{\mathrm{rev}}$ be the reversal of $G$, which keeps the arc records in the same order with their directions swapped. Then:
--   1. the same vector $x$, read on the reversed arcs, satisfies
--   $$
--   \operatorname{div}^{G^{\mathrm{rev}}}_x(v)=-\operatorname{div}^{G}_x(v)\qquad(v\in\mathbb N);
--   $$
--   2. $(x,\,V\setminus X)$ is a flow-cut answer for the reversed query $(G^{\mathrm{rev}},t,s)$.
--
--   So a single oracle answer in one orientation also answers the opposite query in the other orientation.
--
--   **Formalization Note.** Flow-cut answers are the mission predicate `FlowCutAnswer`, $G^{\mathrm{rev}}$ is `reverseNetwork G`, and divergence is `divergence`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, after the proof of Theorem 1.1: 'run the rooted algorithm on G and G^rev ... Reversing the second result back and taking the cheaper candidate gives a global minimum cut.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem reverse_flow_cut_answer (G : Network) (s t : ℕ) (flow : ℕ → ℝ) (X : Finset ℕ)
    (h : FlowCutAnswer G s t flow X) :
    -- the same arc flow, read on the reversed arcs, answers the reversed query (t, s)
    -- with the complementary shore V \ X
    FlowCutAnswer (reverseNetwork G) t s flow (G.vertices \ X) ∧
    ∀ v, divergence (reverseNetwork G) flow v = - divergence G flow v := by sorry

end ChenCapacityTerminals.Exact.Sched
