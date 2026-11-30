-- Prove2me | Theorems.hex_fd.hex_cd.Thm_FactorialHypergraph_log_log_le_two_sqrt_log
-- name    : FactorialHypergraph.log_log_le_two_sqrt_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:25:42.550312+00:00
-- url     : https://prove2.me/theorems/fdcd4ed5-123b-56c3-929e-19db3fc19cda
-- title:
--   Factorial Hypergraph: log log le two sqrt log
-- statement:
--   `log (log x) ≤ 2 √(log x)` for `x > 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L114-L116
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L114-L116

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.log_log_le_two_sqrt_log {x : ℝ} (hx : 1 < x) :
    Real.log (Real.log x) ≤ 2 * Real.sqrt (Real.log x) := by sorry
