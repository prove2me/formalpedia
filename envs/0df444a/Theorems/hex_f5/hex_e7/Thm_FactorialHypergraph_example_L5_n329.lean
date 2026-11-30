-- Prove2me | Theorems.hex_f5.hex_e7.Thm_FactorialHypergraph_example_L5_n329
-- name    : FactorialHypergraph.example_L5_n329
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:02.280079+00:00
-- url     : https://prove2.me/theorems/f5e7e6d0-17a4-4508-84ec-ba3f3c54a6ac
-- title:
--   Factorial Hypergraph: example L5 n329
-- statement:
--   **The auxiliary conditions for `L = 5`, `n = 329`.**
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Example329.lean#L33-L36
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Example329.lean#L33-L36

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_a4.hex_f0.Def_FactorialHypergraph_Example329
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.example_L5_n329 :
    Nat.factorial 5 < 329 ∧ 329 ≤ Nat.factorial 6 ∧ IsRough 5 329 ∧
      ∀ k, 1 ≤ k → k ≤ 5 → ¬ (329 - k.factorial).Prime ∧ 1 < 329 - k.factorial := by sorry
