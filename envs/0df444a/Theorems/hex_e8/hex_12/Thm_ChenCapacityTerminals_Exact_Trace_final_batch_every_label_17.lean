-- Prove2me | Theorems.hex_e8.hex_12.Thm_ChenCapacityTerminals_Exact_Trace_final_batch_every_label_17
-- name    : ChenCapacityTerminals.Exact.Trace.final_batch_every_label_17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:31:44.451325+00:00
-- url     : https://prove2.me/theorems/e812df48-fb94-587a-aff6-8d4c4a6b1424
-- title:
--   Trace example: every remaining label's leaf call returns its pair, a minimum side of value 17
-- statement:
--   This completes the final batch of the Section 4.1 trace example of the source: "The final batch tests the 256 remaining labels and returns 17." It shows that every label, $a$ or $b$, reaches a leaf of the Theorem 3.2 recursion that reports a minimum cut of value 17.
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root $q=0$. Let $z\ge2P+2$ be a fresh supersink. Then for every remaining label $n\in C$, with pair $\{a_i,b_i\}=\{m\in C:\lfloor m/2\rfloor=\lfloor n/2\rfloor\}$:
--   1. the Lemma 3.1 oracle call for $J=\{n\}$ at $U=32$ returns the region $\{a_i,b_i\}$;
--   2. this region is a minimum $q$-to-$n$ sink side of the pinned graph $R$;
--   3. its value is
--   $$
--   f_R(\{a_i,b_i\})=17<32=U .
--   $$
--
--   So all $2P$ leaves of the final batch report the optimum value $17$; for $P=128$ that is the 256 labels of the source.
--
--   **Formalization Note.** The supersink network is `enclosureNetwork R {n} 32 z`. $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, 'Tracing a missed optimum through the schedule' (p. 10): 'The final batch tests the 256 remaining labels and returns 17'; Lemma 3.1 and the Theorem 3.2 recursion.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem final_batch_every_label_17 (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i (so both labels of pair i have n / 2 = i + 1)
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- every one of the 2P labels, a or b: its leaf call at U = 32 returns its pair, which is a
    -- minimum q-to-n sink side of the pinned graph of value 17 < U
    ∀ n ∈ C, (O ⟨enclosureNetwork R {n} 32 z, 0, z⟩).shore.erase z = C.filter (fun m => m / 2 = n / 2) ∧
      OptimalPair R 0 n (C.filter fun m => m / 2 = n / 2) ∧ cut R (C.filter fun m => m / 2 = n / 2) = 17 := by sorry

end ChenCapacityTerminals.Exact.Trace
