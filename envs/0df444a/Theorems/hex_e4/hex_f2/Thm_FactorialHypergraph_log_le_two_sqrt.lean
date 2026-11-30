-- Prove2me | Theorems.hex_e4.hex_f2.Thm_FactorialHypergraph_log_le_two_sqrt
-- name    : FactorialHypergraph.log_le_two_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:25:41.426969+00:00
-- url     : https://prove2.me/theorems/e4f25e87-d35e-5817-83f2-b99a5a2f83a7
-- title:
--   Factorial Hypergraph: log le two sqrt
-- statement:
--   `log t ≤ 2 √t` for `t > 0`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L79-L83
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L79-L83

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by sorry
