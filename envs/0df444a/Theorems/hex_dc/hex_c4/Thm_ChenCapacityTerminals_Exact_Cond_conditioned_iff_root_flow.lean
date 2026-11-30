-- Prove2me | Theorems.hex_dc.hex_c4.Thm_ChenCapacityTerminals_Exact_Cond_conditioned_iff_root_flow
-- name    : ChenCapacityTerminals.Exact.Cond.conditioned_iff_root_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:52:39.242986+00:00
-- url     : https://prove2.me/theorems/dcc4268e-14ac-53b3-b06f-40815a7b6a66
-- title:
--   Conditioning (3) holds at rate $\eta$ iff one root flow delivers $\eta\,b(v)$ to every nonroot
-- statement:
--   This is the conditioning test of Section 4 stated for the mission's networks and its predicate `Conditioned` (inequality (3)): "The property in Corollary 4.1 can be tested without knowing $\lambda$. Attach a supersink and add an arc of capacity $\eta_d b(v)$ from each nonroot $v$ to it. A single flow from the contracted root saturates all these arcs if and only if (3) holds for every remaining set."
--
--   Let $G$ be a valid loopless directed network on the vertex set $V$ with root $r\in V$. Let $b:V\to\mathbb N$ be masses and $\eta\ge0$ a rate. Write $c(u,v)$ for the total capacity of the arcs from $u$ to $v$. The following are equivalent.
--   1. **Conditioning (3).** For every set $X\subseteq V\setminus\{r\}$,
--   $$\eta\, b(X)\ \le\ f_G(X).$$
--   2. **One root flow.** There is a flow $0\le g(u,v)\le c(u,v)$ on ordered pairs such that every nonroot $v$ receives net inflow
--   $$\sum_{u\in V}g(u,v)-\sum_{w\in V}g(v,w)\;=\;\eta\,b(v).$$
--
--   This is the single flow the schedule runs before each batch to check the hypothesis of Theorem 3.2.
--
--   **Formalization Note.** Conditioning is the mission predicate `Conditioned G r b η`. The pair capacity is `weight G {u} {v}`. Parallel arc records are aggregated per ordered pair.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, paragraph after Corollary 4.1: 'A single flow from the contracted root saturates all these arcs if and only if (3) holds for every remaining set'; Section 3, inequality (3).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.Cond

theorem conditioned_iff_root_flow (G : Network) (r : ℕ) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (hr : r ∈ G.vertices) (b : ℕ → ℕ) (η : ℝ) (hη : 0 ≤ η) :
    -- G is conditioned at rate η for the masses b ...
    Conditioned G r b η ↔
    -- ... iff one flow from the root, bounded by the pair capacities, delivers η b(v)
    -- to every nonroot vertex v
    ∃ g : ℕ → ℕ → ℝ, (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      ∀ v ∈ G.vertices \ {r},
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = η * b v := by sorry

end ChenCapacityTerminals.Exact.Cond
