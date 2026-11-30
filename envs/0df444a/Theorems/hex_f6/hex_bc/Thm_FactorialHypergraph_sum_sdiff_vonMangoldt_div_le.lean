-- Prove2me | Theorems.hex_f6.hex_bc.Thm_FactorialHypergraph_sum_sdiff_vonMangoldt_div_le
-- name    : FactorialHypergraph.sum_sdiff_vonMangoldt_div_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:56:36.895586+00:00
-- url     : https://prove2.me/theorems/f6bc9661-e7fd-5c66-8217-69abfd7feee4
-- title:
--   Factorial Hypergraph: sum sdiff von Mangoldt div le
-- statement:
--   The contribution of the proper prime powers `p^k`, `k ≥ 2`, to `∑_{n ≤ N} Λ(n)/n`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L132-L205
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L132-L205

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.sum_sdiff_vonMangoldt_div_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N) \ primesLE N, vonMangoldt n / n
      ≤ ∑ p ∈ primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by sorry
