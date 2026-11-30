-- Prove2me | Theorems.hex_f6.hex_f6.Thm_FactorialHypergraph_level_max_pow_le
-- name    : FactorialHypergraph.level_max_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:22.503651+00:00
-- url     : https://prove2.me/theorems/f6f6e4c7-1fe1-420f-a70c-60e1af7331e8
-- title:
--   Factorial Hypergraph: level max pow le
-- statement:
--   `u = 10`: `y = max P ≤ z` gives `y ^ 10 ≤ z ^ 10 ≤ D`, so the source's remainder range
--   `d ≤ y ^ u` is contained in the Lean remainder range `d ≤ D`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L306-L313
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L306-L313

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.level_max_pow_le {P : Finset ℕ} (hne : P.Nonempty) {z D : ℝ}
    (hPle : ∀ ℓ ∈ P, ((ℓ : ℕ) : ℝ) ≤ z) (hD : z ^ (10 : ℕ) ≤ D) :
    ((P.max' hne : ℕ) : ℝ) ^ (10 : ℕ) ≤ z ^ (10 : ℕ) ∧
      ((P.max' hne : ℕ) : ℝ) ^ (10 : ℕ) ≤ D := by sorry
