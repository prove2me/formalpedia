-- Prove2me | Theorems.hex_e2.hex_c3.Thm_DiestelGraphTheory_planar_kempe_separated_pair
-- name    : DiestelGraphTheory.planar_kempe_separated_pair
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:15:47.76936+00:00
-- url     : https://prove2.me/theorems/e2c39ca3-504a-55f2-b6b1-465130c5da97
-- title:
--   A saturated five-colour neighbourhood has a separated Kempe pair
-- statement:
--   Delete a degree-five vertex from a finite planar graph and properly colour the remaining graph with five colours. If all five colours occur among its neighbours, two of those neighbours are in different connected components of the subgraph induced by their two colours. Swapping colours in one such component frees a colour at the deleted vertex.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), Proposition 5.1.2, pp. 124–125, first proof. This is the separation step using the cyclic order of the five neighbours and the Jordan curve theorem. https://diestel-graph-theory.com/basic.html

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem planar_kempe_separated_pair {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : IsPlanar G) (v : V) (hv : Nat.card (G.neighborSet v) = 5)
    (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin 5))
    (hUsed : ∀ k : Fin 5, ∃ w : ({v}ᶜ : Set V), G.Adj v w.val ∧ c w = k) :
    ∃ x y : ({v}ᶜ : Set V), G.Adj v x.val ∧ G.Adj v y.val ∧ c x ≠ c y ∧
      ¬ ((G.induce ({v}ᶜ : Set V)).induce {w | c w = c x ∨ c w = c y}).Reachable
        ⟨x, Or.inl rfl⟩ ⟨y, Or.inr rfl⟩ := by sorry

end DiestelGraphTheory
