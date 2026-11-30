-- Prove2me | Theorems.hex_db.hex_65.Thm_ChenCapacityTerminals_Exact_Parts_coalesce_prepared_same_optima
-- name    : ChenCapacityTerminals.Exact.Parts.coalesce_prepared_same_optima
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:57:56.922335+00:00
-- url     : https://prove2.me/theorems/db65aa51-56bd-41d1-8009-daca12dde02d
-- title:
--   Section 2: coalescing a positively rooted network yields a prepared instance with the same rooted optima
-- statement:
--   This is the opening of Section 2 of the source on the mission's networks. It reads: "Discard loops and zero-capacity arcs, merge parallel arcs with the same ordered endpoints, and for this orientation discard the arcs entering $r$. These operations preserve all rooted cut values. If some vertices are unreachable from $r$ on positive arcs, their set has entering capacity zero. We may therefore assume $r$ reaches all vertices."
--
--   Let $G$ be a valid directed multigraph on $V$ with nonnegative capacities, let $r\in V$, and suppose $|V|\ge2$. Assume every vertex of $V$ is reachable from $r$ along arcs of positive capacity. Let $G'$ be the coalesced network. Then:
--   1. $G'$ is prepared in the sense of Section 2: valid, rooted at $r$, with at least two vertices; its arcs have distinct endpoints, heads different from $r$ and positive capacities; there is at most one arc per ordered pair; and $r$ still reaches every vertex on positive arcs;
--   2. $G'$ and $G$ have exactly the same rooted optimal sink sides;
--   3. $f_{G'}(X)=f_G(X)$ for every vertex set $X$ with $r\notin X$.
--
--   So the main algorithm may assume a prepared input without loss of generality.
--
--   **Formalization Note.** $G'$ is the mission's `coalesce G r`, the prepared form is the mission predicate `Prepared`, positive reachability is `PositiveReachable`, and optimality is `OptimalRoot`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, first paragraph: 'Discard loops and zero-capacity arcs, merge parallel arcs ... These operations preserve all rooted cut values ... We may therefore assume r reaches all vertices.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Parts

theorem coalesce_prepared_same_optima (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (hn : 2 ≤ G.vertices.card) (hreach : ∀ v ∈ G.vertices, PositiveReachable G r v) :
    -- after the Section 2 preprocessing the instance is prepared ...
    Prepared (coalesce G r) r ∧
    -- ... and it has exactly the same rooted optima, with the same values
    (∀ S, OptimalRoot (coalesce G r) r S ↔ OptimalRoot G r S) ∧
    (∀ X, r ∉ X → cut (coalesce G r) X = cut G X) := by sorry

end ChenCapacityTerminals.Exact.Parts
