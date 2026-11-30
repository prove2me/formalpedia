-- Prove2me | Theorems.hex_f8.hex_c5.Thm_FactorialHypergraph_mem_V
-- name    : FactorialHypergraph.mem_V
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:33:11.832431+00:00
-- url     : https://prove2.me/theorems/f8c5d901-1556-4c53-872e-a0da5cb02109
-- title:
--   Factorial Hypergraph: mem V
-- statement:
--   The Factorial Hypergraph construction uses the mem V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Definitions.lean#L25-L26
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Definitions.lean#L25-L26

import Mathlib
import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mem_V {L k : ℕ} : k ∈ V L ↔ 2 ≤ k ∧ k ≤ L := by sorry
