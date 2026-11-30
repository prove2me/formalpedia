-- Prove2me | Theorems.hex_f0.hex_c5.Thm_FactorialHypergraph_chi5_vonMangoldt_sum_bounded
-- name    : FactorialHypergraph.chi5_vonMangoldt_sum_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:19.9539+00:00
-- url     : https://prove2.me/theorems/f0c5e78a-3c17-5fba-95f7-b20fab45290d
-- title:
--   Factorial Hypergraph: chi5 von Mangoldt sum bounded
-- statement:
--   The conclusion in the form used later.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L307-L312
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L307-L312

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.chi5_vonMangoldt_sum_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |∑ n ∈ Finset.Icc 1 N, chi5 n * ArithmeticFunction.vonMangoldt n / n| ≤ C := by sorry
