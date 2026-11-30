-- Prove2me | Theorems.hex_f7.hex_e3.Thm_FactorialHypergraph_remainder_sum_mono
-- name    : FactorialHypergraph.remainder_sum_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:39.19133+00:00
-- url     : https://prove2.me/theorems/f7e3a949-0bce-58bf-9525-d18f61b55dfe
-- title:
--   Factorial Hypergraph: remainder sum mono
-- statement:
--   Monotonicity of the remainder sum in the level: the source remainder sum, truncated at
--   `y ^ 10`, is bounded by the Lean remainder sum, truncated at `D ≥ y ^ 10`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L317-L325
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L317-L325

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.remainder_sum_mono (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) {D₁ D₂ : ℝ}
    (h : D₁ ≤ D₂) :
    ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D₁), f d
      ≤ ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D₂), f d := by sorry
