-- Prove2me | Theorems.hex_fa.hex_1a.Thm_ChenCapacityTerminals_Exact_Arb_two_phase_network_sizes
-- name    : ChenCapacityTerminals.Exact.Arb.two_phase_network_sizes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:11:24.970668+00:00
-- url     : https://prove2.me/theorems/fa1ab831-d443-5ed3-bbc8-f464901f0816
-- title:
--   Corollary 5.1 size accounting: $\le n+m+2$ vertices and $3m+n$ arcs, then $n+1$ vertices and $2m+n$ arcs
-- statement:
--   This is the size accounting for the two flow networks in the proof of Corollary 5.1 of the source (weighted arboricity). Section 5 says: "We include the size accounting because its first network can have an edge-vertex for every input edge." The proof adds: "This network has $n+1$ vertices and $O(m+n)$ arcs. The assignment network may have $O(m+n)$ vertices but has just as many arcs and uses only an ordinary fixed-pair flow."
--
--   Let $V$ be a set of $n$ vertices and let $m$ be the number of edge records.
--   1. The assignment network of the first phase has:
--      - vertices: the source $s$, the sink $z$, the vertices of $V$, and one edge-vertex label per edge;
--      - arcs: $s\to\ell_e$, $\ell_e\to x_e$ and $\ell_e\to y_e$ for each edge, and $v\to z$ for each $v\in V$.
--
--      It has at most $n+m+2$ vertices and exactly $3m+n$ arcs.
--   2. The directed network of the second phase has:
--      - vertices: $V$ together with a fresh root $r\notin V$;
--      - arcs: two arcs per edge record (one carrying each share), and one root arc $r\to v$ for each $v\in V$.
--
--      It has exactly $n+1$ vertices and $2m+n$ arcs.
--
--   So both networks have size $O(m+n)$.
--
--   **Formalization Note.** The networks are written exactly as in the platform theorems `Arb.assignment_network_oracle_test` and `Arb.directed_assignment_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5 ('We include the size accounting because its first network can have an edge-vertex for every input edge') and proof of Corollary 5.1 ('This network has n + 1 vertices and O(m + n) arcs. The assignment network may have O(m + n) vertices but has just as many arcs').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Arb

theorem two_phase_network_sizes (V : Finset ℕ) (s z r : ℕ) (q K : ℝ) (hr : r ∉ V)
    (edges : List (ℕ × ℕ × ℕ × ℝ)) (shares : List (Arc × ℝ)) :
    -- the assignment (edge-vertex) network of the first phase
    let A : Network := ⟨insert s (insert z (V ∪ (edges.map fun e => e.1).toFinset)),
      (edges.flatMap fun e => [(⟨s, e.1, e.2.2.2⟩ : Arc), ⟨e.1, e.2.1, K⟩, ⟨e.1, e.2.2.1, K⟩]) ++
        V.toList.map fun v => (⟨v, z, q⟩ : Arc)⟩
    -- the directed network of the second phase
    let load : ℕ → ℝ := fun v => (shares.map fun e => (if e.1.tail = v then e.2 else 0) +
      (if e.1.head = v then e.1.capacity - e.2 else 0)).sum
    let D : Network := ⟨insert r V,
      (shares.map fun e => (⟨e.1.head, e.1.tail, e.2⟩ : Arc)) ++
      (shares.map fun e => (⟨e.1.tail, e.1.head, e.1.capacity - e.2⟩ : Arc)) ++
      (V.toList.map fun v => (⟨r, v, q - load v⟩ : Arc))⟩
    -- the assignment network has at most n + m + 2 vertices and exactly 3m + n arcs ...
    A.vertices.card ≤ V.card + edges.length + 2 ∧ A.arcs.length = 3 * edges.length + V.card ∧
    -- ... and the directed network has n + 1 vertices and 2m + n arcs
    D.vertices.card = V.card + 1 ∧ D.arcs.length = 2 * shares.length + V.card := by sorry

end ChenCapacityTerminals.Exact.Arb
