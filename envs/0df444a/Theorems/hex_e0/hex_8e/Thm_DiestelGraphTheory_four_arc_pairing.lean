-- Prove2me | Theorems.hex_e0.hex_8e.Thm_DiestelGraphTheory_four_arc_pairing
-- name    : DiestelGraphTheory.four_arc_pairing
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:25:51.59555+00:00
-- url     : https://prove2.me/theorems/e08e8c70-f8e4-568a-9032-222c0aa28abb
-- title:
--   Alternating polygonal spokes obstruct disjoint connecting paths
-- statement:
--   For four planar arcs meeting only at their common origin, some pairing of their endpoints has the following property. Two paths connecting the paired endpoints, with the first path simple and both paths avoiding the spokes except at their specified endpoints, must intersect.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), Proposition 5.1.2, first proof, local cyclic order and the Jordan curve separation of alternating Kempe chains. https://diestel-graph-theory.com/basic.html

import Definitions.hex_ca.hex_0e.Def_DiestelGraphTheory_PolygonalArc

namespace DiestelGraphTheory

theorem four_arc_pairing (o : ℝ × ℝ) (x : Fin 4 → ℝ × ℝ) (e : Fin 4 → Set (ℝ × ℝ))
    (hArc : ∀ i, IsArcBetween (e i) o (x i))
    (hMeet : ∀ i j, i ≠ j → e i ∩ e j ⊆ {o}) :
    ∃ σ : Equiv.Perm (Fin 4),
      ∀ (p : Path (x (σ 0)) (x (σ 2))) (q : Path (x (σ 1)) (x (σ 3))),
        Function.Injective p → o ∉ Set.range p →
        (∀ z ∈ Set.range p, ∀ i, z ∈ e i →
          z = x i ∧ (i = σ 0 ∨ i = σ 2)) →
        (∀ z ∈ Set.range q, ∀ i, z ∈ e i →
          z = x i ∧ (i = σ 1 ∨ i = σ 3)) →
        ¬ Disjoint (Set.range p) (Set.range q) := by sorry

end DiestelGraphTheory
