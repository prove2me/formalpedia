-- Prove2me | Theorems.hex_fa.hex_cc.Thm_ChenCapacityTerminals_Exact_Batch_one_group_single_flow
-- name    : ChenCapacityTerminals.Exact.Batch.one_group_single_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:12:26.015134+00:00
-- url     : https://prove2.me/theorems/facc927f-d5ab-54f9-9b2b-4a215c819cf1
-- title:
--   Lemma 3.1 by one flow: the minimum supersink cut gives $B$ minimizing $f_D(X)-U|J\cap X|$, with $b(B)\le (U/\eta)|J\cap B|$
-- statement:
--   This is Lemma 3.1 ("One group of terminals, following [Qua26]") on the mission's networks, including its last sentence: "A single fixed-pair flow finds such a $B$." The proof says: "Add a supersink $z$ and arcs $t\to z$ of capacity $U$ for all $t\in J$. A cut with ordinary sink vertices $X$ has augmented value $f_D(X)+U|J\setminus X|$. Thus any minimum cut gives the stated minimizer."
--
--   Let $D$ be a valid loopless directed network on the vertex set $V$ with root $q\in V$. Let $J\subseteq V\setminus\{q\}$ be a group of terminals and $U\ge0$ a threshold. Add a fresh supersink $z\notin V$ and an arc $t\to z$ of capacity $U$ for each $t\in J$. Then one maximum $q$-to-$z$ flow in the augmented network, of value $\mathrm{val}$, comes with a minimum cut whose ordinary sink vertices $B\subseteq V\setminus\{q\}$ satisfy:
--   1. $B$ minimizes the objective of Lemma 3.1 over all sets $X$ of nonroots:
--   $$f_D(B)-U\,|J\cap B|\ \le\ f_D(X)-U\,|J\cap X| ;$$
--   2. part 3 of Lemma 3.1 holds: $f_D(B)\le U|J\cap B|$, and if $D$ is conditioned at rate $\eta>0$ for masses $b$ (inequality (3)), then
--   $$b(B)\ \le\ \frac U\eta\,|J\cap B| .$$
--
--   **Formalization Note.** The supersink is the label `dummy G` $=\max V+1$. The augmented network appends one arc record $t\to z$ per terminal. Flows are functions on ordered pairs bounded by `weight`, and conditioning is the mission predicate `Conditioned`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Lemma 3.1 (One group of terminals, following [Qua26]) parts 3 and the final sentence 'A single fixed-pair flow finds such a B', with its proof via a supersink.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem one_group_single_flow (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (q : ℕ) (hq : q ∈ G.vertices) (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {q})
    (U : ℝ) (hU : 0 ≤ U) :
    -- the supersink z and the augmented network D with an arc t → z of capacity U per t ∈ J
    let z : ℕ := dummy G
    let D : Network := ⟨insert z G.vertices, G.arcs ++ J.toList.map fun t => ⟨t, z, U⟩⟩
    ∃ (val : ℝ) (g : ℕ → ℕ → ℝ) (B : Finset ℕ),
      -- one q-to-z flow in D of value val ...
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight D {u} {v}) ∧
      (∀ v ∈ D.vertices, v ≠ q → v ≠ z →
        (D.vertices.sum fun u => g u v) - (D.vertices.sum fun w => g v w) = 0) ∧
      (D.vertices.sum fun u => g u z) - (D.vertices.sum fun w => g z w) = val ∧
      -- ... whose minimum cut has ordinary sink vertices B ...
      B ⊆ G.vertices \ {q} ∧ cut D (insert z B) = val ∧
      -- ... and B minimizes f(X) - U |J ∩ X| over all sets of nonroots (Lemma 3.1)
      (∀ X ⊆ G.vertices \ {q},
        cut G B - U * (J ∩ B).card ≤ cut G X - U * (J ∩ X).card) ∧
      -- part 3 of Lemma 3.1
      cut G B ≤ U * (J ∩ B).card ∧
      ∀ (b : ℕ → ℕ) (η : ℝ), 0 < η → Conditioned G q b η →
        (mass b B : ℝ) ≤ U / η * (J ∩ B).card := by sorry

end ChenCapacityTerminals.Exact.Batch
