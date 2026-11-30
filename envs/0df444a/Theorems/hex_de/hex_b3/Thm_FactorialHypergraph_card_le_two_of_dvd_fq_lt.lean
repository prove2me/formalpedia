-- Prove2me | Theorems.hex_de.hex_b3.Thm_FactorialHypergraph_card_le_two_of_dvd_fq_lt
-- name    : FactorialHypergraph.card_le_two_of_dvd_fq_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:47:37.96667+00:00
-- url     : https://prove2.me/theorems/deb37ed0-d517-582a-a6e0-7e29c7137c5d
-- title:
--   Factorial Hypergraph: card le two of dvd fq lt
-- statement:
--   For every prime `q`, at most two indices `i < q` satisfy `q ∣ f(i)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L373-L400
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L373-L400

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_le_two_of_dvd_fq_lt {q : ℕ} (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < q) (hdvd : ∀ i ∈ s, q ∣ fq i) : s.card ≤ 2 := by sorry
