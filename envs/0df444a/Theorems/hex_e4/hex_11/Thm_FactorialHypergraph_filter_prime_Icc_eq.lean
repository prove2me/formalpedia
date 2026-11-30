-- Prove2me | Theorems.hex_e4.hex_11.Thm_FactorialHypergraph_filter_prime_Icc_eq
-- name    : FactorialHypergraph.filter_prime_Icc_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:57:08.041733+00:00
-- url     : https://prove2.me/theorems/e411f8aa-914a-4e05-9f37-796ad85167f2
-- title:
--   Factorial Hypergraph: filter prime Icc eq
-- statement:
--   The primes up to `N`, as a filter of `Icc 1 N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L235-L241
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L235-L241

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.filter_prime_Icc_eq (N : ℕ) :
    (Finset.Icc 1 N).filter (fun n => Nat.Prime n) = primesLE N := by sorry
