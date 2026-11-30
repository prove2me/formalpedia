-- Prove2me | Theorems.hex_ff.hex_90.Thm_FactorialHypergraph_card_dvd_fq_le
-- name    : FactorialHypergraph.card_dvd_fq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:03:12.499199+00:00
-- url     : https://prove2.me/theorems/ff9046b6-5426-5e6d-9773-7692072aac6f
-- title:
--   Factorial Hypergraph: card dvd fq le
-- statement:
--   **The counting step of Lemma 3.2.**  For a prime `p ≠ 2, 5` and `a ≥ 1`, at most
--   `ρ(p)·(N/pᵃ + 1) ≤ 2(N/pᵃ + 1)` indices `1 ≤ i ≤ N` satisfy `pᵃ ∣ f(i)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L332-L365
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L332-L365

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_dvd_fq_le {p a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (N : ℕ) : ((Finset.Icc 1 N).filter (fun i => p ^ a ∣ fq i)).card ≤ (N / p ^ a + 1) * 2 := by sorry
