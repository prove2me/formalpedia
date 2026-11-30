-- Prove2me | Theorems.hex_eb.hex_39.Thm_FactorialHypergraph_exists_indepSet_card
-- name    : FactorialHypergraph.exists_indepSet_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:29:43.841141+00:00
-- url     : https://prove2.me/theorems/eb396428-0bad-59df-9eae-8e81b5a46032
-- title:
--   Factorial Hypergraph: exists indep Set card
-- statement:
--   Unit-weight form of the independent-set lemma.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/ConflictGraph.lean#L112-L118
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/ConflictGraph.lean#L112-L118

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem FactorialHypergraph.exists_indepSet_card (G : SimpleGraph α) [DecidableRel G.Adj] (D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) :
    ∃ s : Finset α, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
      (Fintype.card α : ℝ) ≤ (D + 1) * s.card := by sorry
