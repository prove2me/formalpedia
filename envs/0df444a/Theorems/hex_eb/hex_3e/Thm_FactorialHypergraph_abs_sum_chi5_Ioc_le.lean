-- Prove2me | Theorems.hex_eb.hex_3e.Thm_FactorialHypergraph_abs_sum_chi5_Ioc_le
-- name    : FactorialHypergraph.abs_sum_chi5_Ioc_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:48:46.181466+00:00
-- url     : https://prove2.me/theorems/eb3e6781-ab2d-5501-9b54-258561564d8e
-- title:
--   Factorial Hypergraph: abs sum chi5 Ioc le
-- statement:
--   The sums of `χ₅` over an interval are bounded by `2`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L88-L101
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L88-L101

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.abs_sum_chi5_Ioc_le (M N : ℕ) : |∑ n ∈ Finset.Ioc M N, chi5 n| ≤ 2 := by sorry
