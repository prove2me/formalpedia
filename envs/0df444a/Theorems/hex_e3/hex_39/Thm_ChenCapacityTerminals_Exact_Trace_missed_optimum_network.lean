-- Prove2me | Theorems.hex_e3.hex_39.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_network
-- name    : ChenCapacityTerminals.Exact.Trace.missed_optimum_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:26:37.312693+00:00
-- url     : https://prove2.me/theorems/e3395a2e-346e-51be-b7c8-6b9dcfd1b063
-- title:
--   Section 4.1 trace example as a network: pairs are optimal rooted sides of value 17, and $\{h\}$ is a minimum $r$-$h$ side of value $87+2P$
-- statement:
--   This is the worked example "Tracing a missed optimum through the schedule" in Section 4.1 of the source, stated on the mission's network type with its rooted and fixed-pair optimality predicates. The source describes it as follows: "Consider $r$, a vertex $h$, and 128 disjoint pairs $(a_i,b_i)$. Give $r\to h$ capacity 87, give each $r\to a_i$ capacity 17, and give both arcs between $a_i,b_i$ capacity 101. Both vertices of every pair send one unit to $h$. Every whole pair is an optimal sink side of value 17 ... With root $r$ the singleton $\{a_1\}$ supplies an initial upper bound of 118 ... the only initial terminal is $h$. Its pair cut has value 343."
--
--   For any number $P$ of pairs, label the vertices $r=0$, $h=1$, $a_i=2+2i$ and $b_i=3+2i$. Let $G$ be the network with one arc record $u\to v$ for every ordered pair of vertices, carrying the example's capacity (zero where the example has no arc). Then:
--   1. $G$ is valid;
--   2. for every $i$, the pair $\{a_i,b_i\}$ is an optimal rooted sink side for root $r$, of value 17;
--   3. for every $i$, the singleton $\{a_i\}$ has value $118=17+101$;
--   4. $\{h\}$ is a minimum $r$-to-$h$ sink side, of value
--   $$
--   f(\{h\})=87+2P,
--   $$
--   which is 343 for $P=128$.
--
--   So the initial batch, whose only terminal is $h$, finds the value $343$, far above the optimum $17$. The optimum is recovered only in the final batch.
--
--   **Formalization Note.** The capacities are the platform definition `ChenCapacityTerminals.Exact.Trace.cap` on the vertex type `TV P`, transported to natural-number labels by an injective encoding. Zero-capacity records do not change any cut value.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, paragraph 'Tracing a missed optimum through the schedule' (p. 10): 'Every whole pair is an optimal sink side of value 17 ... the singleton {a1} supplies an initial upper bound of 118 ... the only initial terminal is h. Its pair cut has value 343'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem missed_optimum_network (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    -- one arc record for every ordered pair of vertices, with the capacities of the example
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    G.Valid ∧
    -- every whole pair {a_i, b_i} is an optimal rooted sink side of value 17 ...
    (∀ i : Fin P, OptimalRoot G 0 {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} ∧
      cut G {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17) ∧
    -- ... each singleton {a_i} gives the initial upper bound 118 ...
    (∀ i : Fin P, cut G {2 + 2 * (i : ℕ)} = 118) ∧
    -- ... and {h} is a minimum r-to-h sink side, of value 87 + 2P (343 for P = 128)
    OptimalPair G 0 1 {1} ∧ cut G {1} = 87 + 2 * P := by sorry

end ChenCapacityTerminals.Exact.Trace
