-- Prove2me | Theorems.hex_ee.hex_03.Thm_ChenCapacityTerminals_Exact_Oracle_root_and_sink_arc_normalized_size
-- name    : ChenCapacityTerminals.Exact.Oracle.root_and_sink_arc_normalized_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:12:39.702237+00:00
-- url     : https://prove2.me/theorems/ee03b27d-9b96-517a-b429-5200a1ff0e94
-- title:
--   Normalized size: the root network costs at most $2n$, each temporary sink arc at most $1$
-- statement:
--   This is the size accounting for the oracle calls in Section 4 of the source (resource-bound paragraph): "Measure a network $H$ by $s(H)=|V(H)|+(n/M)|E(H)|$. ... The root network has $s=O(n)$; every temporary sink arc costs $n/M\le 1$."
--
--   Let $G$ be a directed network with $n=|V(G)|$ vertices and $m$ arcs, and put $M=m+n$. For a network $H$ define its normalized size
--   $$
--   s(H)=|V(H)|+\frac{n}{M}\,|E(H)| .
--   $$
--   Then:
--   1. the root network has $s(G)\le 2n$;
--   2. for every network $H$, every vertex $z$ and every list of $k$ extra arcs, the network obtained from $H$ by adding the sink vertex $z$ and appending the $k$ arcs satisfies
--   $$
--   s\bigl(H+z+\{e_1,\dots,e_k\}\bigr)\le s(H)+1+k .
--   $$
--
--   So each temporary sink arc costs at most one unit of normalized size, and the added sink vertex costs at most one more.
--
--   **Formalization Note.** $s$ is the mission's `normalizedSize n M H` (with $n/M$ read as $0$ when $M=0$), and $M$ is `G.size`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, resource-bound paragraph: 'Measure a network H by s(H) = |V(H)| + (n/M)|E(H)| ... The root network has s = O(n); every temporary sink arc costs n/M <= 1.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem root_and_sink_arc_normalized_size (G : Network) :
    let n : ℕ := G.vertices.card
    let M : ℕ := G.size
    -- the root network has normalized size s(G) ≤ 2n ...
    normalizedSize n M G ≤ 2 * n ∧
    -- ... and appending k temporary sink arcs (and a sink vertex) to any network H
    -- raises its normalized size by at most 1 + k
    ∀ (H : Network) (z : ℕ) (extra : List Arc),
      normalizedSize n M ⟨insert z H.vertices, H.arcs ++ extra⟩ ≤
        normalizedSize n M H + 1 + extra.length := by sorry

end ChenCapacityTerminals.Exact.Oracle
