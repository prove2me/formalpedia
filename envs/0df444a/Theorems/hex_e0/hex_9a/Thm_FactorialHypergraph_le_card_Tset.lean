-- Prove2me | Theorems.hex_e0.hex_9a.Thm_FactorialHypergraph_le_card_Tset
-- name    : FactorialHypergraph.le_card_Tset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:42:36.238668+00:00
-- url     : https://prove2.me/theorems/e09ab33a-6712-521e-8b61-d2dbca1b01b3
-- title:
--   Factorial Hypergraph: le card Tset
-- statement:
--   `H ≥ L/m - 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L184-L214
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L184-L214

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.le_card_Tset (L m a : ℕ) (hm : 0 < m) (ham : a < m) :
    (L : ℝ) / (m : ℝ) - 1 ≤ ((Tset L m a).card : ℝ) := by sorry
