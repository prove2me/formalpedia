-- Prove2me | Theorems.hex_eb.hex_94.Thm_ChenCapacityTerminals_Exact_Trace_sibling_regions_add
-- name    : ChenCapacityTerminals.Exact.Trace.sibling_regions_add
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:24:30.963719+00:00
-- url     : https://prove2.me/theorems/eb94015a-04ac-5fa8-beed-8bb89db8c538
-- title:
--   Trace example: sibling regions overlap in whole pairs, yet their masses add to at most $5|J_1\cup J_2|$
-- statement:
--   This illustrates, on the Section 4.1 trace example of the source, the accounting principle behind Theorem 3.2. The introduction states: "Split the group in half and recurse. Sibling regions can overlap substantially in vertices. Their active terminal labels are disjoint, so the region-size bounds add across a level."
--
--   Let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root $0$. Use the masses $b(a_i)=3$, $b(b_i)=2$. Let $J_1,J_2\subseteq C$ be two sibling groups with disjoint labels, and let $B_1,B_2$ be the regions returned by the Lemma 3.1 oracle calls at $U=32$. Then:
--   1. the region masses add up to at most five per label of the parent group:
--   $$
--   b(B_1)+b(B_2)\ \le\ 5\,|J_1\cup J_2| ;
--   $$
--   2. nevertheless the regions overlap: if $a_i\in J_1$ and $b_i\in J_2$, then the whole pair $\{a_i,b_i\}$ lies in $B_1\cap B_2$.
--
--   So the size bounds are charged to disjoint labels, while the regions themselves may share vertices. Splitting all $P$ pairs between the two halves makes $B_1=B_2=C$.
--
--   **Formalization Note.** The regions are `(O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z` for a lawful exact oracle `O` and fresh supersink `z`, as in `ChenCapacityTerminals.Exact.Trace.final_batch_group_regions`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1 (p. 3: 'Sibling regions can overlap substantially in vertices. Their active terminal labels are disjoint, so the region-size bounds add across a level'); Theorem 3.2 (p. 7); trace example of Section 4.1 (p. 10).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem sibling_regions_add (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- two sibling groups with disjoint active labels
    ∀ J₁ ⊆ C, ∀ J₂ ⊆ C, Disjoint J₁ J₂ →
      -- their regions' masses add to at most 5 per active label of the parent group ...
      ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J₁ 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) +
          ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J₂ 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
        5 * (J₁ ∪ J₂).card ∧
      -- ... although the regions share a whole pair whenever the siblings split it
      ∀ i : ℕ, 2 + 2 * i ∈ J₁ → 3 + 2 * i ∈ J₂ →
        ({2 + 2 * i, 3 + 2 * i} : Finset ℕ) ⊆
          (O ⟨enclosureNetwork R J₁ 32 z, 0, z⟩).shore.erase z ∩ (O ⟨enclosureNetwork R J₂ 32 z, 0, z⟩).shore.erase z := by sorry

end ChenCapacityTerminals.Exact.Trace
