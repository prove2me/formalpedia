-- Prove2me | Theorems.hex_ef.hex_70.Thm_FactorialHypergraph_mem_primesIn
-- name    : FactorialHypergraph.mem_primesIn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:40:30.635537+00:00
-- url     : https://prove2.me/theorems/ef70eef5-b238-52db-9508-ee49d50db1c2
-- title:
--   Factorial Hypergraph: mem primes In
-- statement:
--   The Factorial Hypergraph construction uses the mem primes In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L44-L45
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L44-L45

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mem_primesIn {a b q : ℕ} : q ∈ primesIn a b ↔ (a < q ∧ q ≤ b) ∧ q.Prime := by sorry
