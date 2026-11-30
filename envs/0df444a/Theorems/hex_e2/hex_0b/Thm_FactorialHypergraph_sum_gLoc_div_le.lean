-- Prove2me | Theorems.hex_e2.hex_0b.Thm_FactorialHypergraph_sum_gLoc_div_le
-- name    : FactorialHypergraph.sum_gLoc_div_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:29.147623+00:00
-- url     : https://prove2.me/theorems/e20ba212-94cd-5c60-b107-78b413928dc4
-- title:
--   Factorial Hypergraph: sum g Loc div le
-- statement:
--   The sum of the local weights over all primes `p ≤ N`, reduced to the reciprocal sum over
--   the primes with `χ₅(p) = 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L237-L296
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L237-L296

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sum_gLoc_div_le (N : ℕ) :
    ∑ p ∈ Nat.primesBelow (N + 1), gLoc p / ((p : ℝ) - 1)
      ≤ 2 * (∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p) + 10 := by sorry
