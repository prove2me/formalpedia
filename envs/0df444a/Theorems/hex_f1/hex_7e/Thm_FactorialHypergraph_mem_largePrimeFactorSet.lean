-- Prove2me | Theorems.hex_f1.hex_7e.Thm_FactorialHypergraph_mem_largePrimeFactorSet
-- name    : FactorialHypergraph.mem_largePrimeFactorSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:20:47.770699+00:00
-- url     : https://prove2.me/theorems/f17ed4be-c6a9-5d0d-80b6-923c19e1e0a0
-- title:
--   Factorial Hypergraph: mem large Prime Factor Set
-- statement:
--   The Factorial Hypergraph construction uses the mem large Prime Factor Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L90-L93
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L90-L93

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.mem_largePrimeFactorSet {N i : ℕ} :
    i ∈ largePrimeFactorSet N ↔
      (1 ≤ i ∧ i ≤ N) ∧ ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ (i : ℝ) * Real.log i / 40 < q := by sorry
