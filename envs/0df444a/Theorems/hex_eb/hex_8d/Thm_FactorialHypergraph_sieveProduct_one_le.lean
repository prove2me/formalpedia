-- Prove2me | Theorems.hex_eb.hex_8d.Thm_FactorialHypergraph_sieveProduct_one_le
-- name    : FactorialHypergraph.sieveProduct_one_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:06.182986+00:00
-- url     : https://prove2.me/theorems/eb8d658c-1939-54b3-b7cc-55415611d2e3
-- title:
--   Factorial Hypergraph: sieve Product one le
-- statement:
--   **UNCONDITIONAL.**  (The Mertens/`χ₅` input it uses, `sum_inv_primes_chi5`, is proved
--   unconditionally in `FactorialHypergraph/MertensSecond.lean`; this docstring previously said
--   "CONDITIONAL", which was stale.)
--   `V_1(z) ≤ C / log z` for `z ≥ 16`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L323-L415
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L323-L415

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sieveProduct_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 16 ≤ z → sieveProduct 1 z ≤ C / Real.log z := by sorry
