-- Prove2me | Theorems.hex_fc.hex_22.Thm_FactorialHypergraph_sum_card_divisors_le
-- name    : FactorialHypergraph.sum_card_divisors_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:14.962313+00:00
-- url     : https://prove2.me/theorems/fc22e77a-a308-41bc-a127-58933e869f4b
-- title:
--   Factorial Hypergraph: sum card divisors le
-- statement:
--   `∑_{d ≤ M} τ(d) ≤ M (1 + log M)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L32-L56
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L32-L56

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_card_divisors_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℕ) : ℝ) ≤ (M : ℝ) * (1 + Real.log M) := by sorry
