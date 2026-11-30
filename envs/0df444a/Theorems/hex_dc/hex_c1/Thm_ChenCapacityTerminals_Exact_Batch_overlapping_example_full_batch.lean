-- Prove2me | Theorems.hex_dc.hex_c1.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_example_full_batch
-- name    : ChenCapacityTerminals.Exact.Batch.overlapping_example_full_batch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:16.060629+00:00
-- url     : https://prove2.me/theorems/dcc16442-0d43-5576-b738-25928dadf728
-- title:
--   Figure 1, one batch with $J=\{1,2,3,4\}$: region $\{x,1,2,3,4\}$; every leaf reports its exact pair value 2
-- statement:
--   This runs one batch of the source's Section 3 recursion (Lemma 3.1 followed by leaf queries on the restriction) on the "Overlapping regions" example (Figure 1), with all four terminals in one group. The source says: "When constructing a child, scan its parent once, retain arcs with heads in the child, and redirect external tails to its root ... Vertex identifiers in a restriction carry the original labels, so a leaf reports its sink vertices directly. Its flow value already equals their original cost." For the example it adds: "Each individual terminal has a cut of value two, witnessed by the set consisting of that terminal and $x$."
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the Figure 1 network: root $q=0$, terminals $1,2,3,4$, nontarget $x=5$, with
--   - $q\to x$ and $q\to i$ of capacity one;
--   - $x\to i$ of capacity ten.
--
--   Take $J=\{1,2,3,4\}$, $U=5$ and a fresh supersink $z\ge6$. Let $B$ be the region returned by the single oracle call of Lemma 3.1. Let $R$ be the restriction of $G$ to $B$: vertex set $B\cup\{q\}$, the arcs with head in $B$, and external tails redirected to $q$. Then:
--   1. $B=\{x,1,2,3,4\}$, the unique minimizer of $f(X)-5|J\cap X|$, whose value is $5-20=-15$;
--   2. for every terminal $t\in J$, the oracle's answer $X_t$ to the leaf query $(R,q,t)$ satisfies
--   $$
--   f_R(X_t)=f_G(X_t)=2<U,
--   $$
--   and $X_t$ is a minimum $q$-to-$t$ sink side of the original graph.
--
--   So the whole group survives into a single region, and each leaf reports its exact original pair value.
--
--   **Formalization Note.** $G$ is the complete arc-record network of the example's capacity matrix, as in `ChenCapacityTerminals.Exact.Batch.overlapping_regions_network`, and the supersink network is `enclosureNetwork G J 5 z`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Lemma 3.1 and the restriction/leaf paragraph of Section 3 ('retain arcs with heads in the child, and redirect external tails to its root ... Its flow value already equals their original cost'); 'Overlapping regions' example, Figure 1 ('Each individual terminal has a cut of value two').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem overlapping_example_full_batch (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- one batch with all four terminals at threshold U = 5
    let J : Finset ℕ := {1, 2, 3, 4}
    let B : Finset ℕ := (O ⟨enclosureNetwork G J 5 z, 0, z⟩).shore.erase z
    -- the restriction to the region, with external tails redirected to the root
    let R : Network := ⟨insert 0 B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else 0, e.head, e.capacity⟩)⟩
    -- the region is {x, 1, 2, 3, 4} ...
    B = {5, 1, 2, 3, 4} ∧
    -- ... and every leaf query q → t in the restriction reports the exact pair value 2 < U,
    -- with a shore that is a minimum q-to-t sink side of the original graph
    (∀ t ∈ J, cut R (O ⟨R, 0, t⟩).shore = 2 ∧ cut G (O ⟨R, 0, t⟩).shore = 2 ∧
      OptimalPair G 0 t (O ⟨R, 0, t⟩).shore) := by sorry

end ChenCapacityTerminals.Exact.Batch
