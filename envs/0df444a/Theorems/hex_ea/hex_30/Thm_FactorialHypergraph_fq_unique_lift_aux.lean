-- Prove2me | Theorems.hex_ea.hex_30.Thm_FactorialHypergraph_fq_unique_lift_aux
-- name    : FactorialHypergraph.fq_unique_lift_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:41:39.839065+00:00
-- url     : https://prove2.me/theorems/ea30a339-f7da-5a87-a2ac-0f2494805246
-- title:
--   Factorial Hypergraph: fq unique lift aux
-- statement:
--   Auxiliary form of the Hensel step, with the two indices ordered.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L120-L146
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L120-L146

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.fq_unique_lift_aux {p a i j : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (hji : j ≤ i) (hi : p ^ a ∣ fq i) (hj : p ^ a ∣ fq j) (hij : i ≡ j [MOD p]) :
    i ≡ j [MOD p ^ a] := by sorry
