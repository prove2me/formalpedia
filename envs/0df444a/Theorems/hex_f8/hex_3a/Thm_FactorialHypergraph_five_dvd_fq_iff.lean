-- Prove2me | Theorems.hex_f8.hex_3a.Thm_FactorialHypergraph_five_dvd_fq_iff
-- name    : FactorialHypergraph.five_dvd_fq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:00.632356+00:00
-- url     : https://prove2.me/theorems/f83aad11-d477-405a-8fb5-ae078105d44f
-- title:
--   Factorial Hypergraph: five dvd fq iff
-- statement:
--   `5 ∣ f(i)` if and only if `i ≡ 1 (mod 5)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L64-L85
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L64-L85

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.five_dvd_fq_iff (i : ℕ) : 5 ∣ fq i ↔ i % 5 = 1 := by sorry
