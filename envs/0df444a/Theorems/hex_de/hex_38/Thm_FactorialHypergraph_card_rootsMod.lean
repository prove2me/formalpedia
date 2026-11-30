-- Prove2me | Theorems.hex_de.hex_38.Thm_FactorialHypergraph_card_rootsMod
-- name    : FactorialHypergraph.card_rootsMod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:41:55.770365+00:00
-- url     : https://prove2.me/theorems/de38f451-d24e-5fa1-b709-3a9feb0f37a1
-- title:
--   Factorial Hypergraph: card roots Mod
-- statement:
--   **Equation (3.5)**, first form: for an odd prime `p`, the number of roots of `f`
--   modulo `p` is `1 + (5/p)`, where `(5/p)` is the Legendre symbol.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L168-L209
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L168-L209

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_rootsMod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((rootsMod p).card : ℤ) = legendreSym p 5 + 1 := by sorry
