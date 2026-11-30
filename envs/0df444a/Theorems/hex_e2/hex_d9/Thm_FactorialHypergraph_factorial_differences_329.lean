-- Prove2me | Theorems.hex_e2.hex_d9.Thm_FactorialHypergraph_factorial_differences_329
-- name    : FactorialHypergraph.factorial_differences_329
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:26:57.274361+00:00
-- url     : https://prove2.me/theorems/e2d98834-2af7-5504-8d8f-e5216a7b9313
-- title:
--   Factorial Hypergraph: factorial differences 329
-- statement:
--   The factorial differences `329 - k!`, `1 ≤ k ≤ 5`, are all composite.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Example329.lean#L26-L30
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Example329.lean#L26-L30

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_a4.hex_f0.Def_FactorialHypergraph_Example329
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.factorial_differences_329 :
    ∀ k, 1 ≤ k → k ≤ 5 → ¬ (329 - k.factorial).Prime ∧ 1 < 329 - k.factorial := by sorry
