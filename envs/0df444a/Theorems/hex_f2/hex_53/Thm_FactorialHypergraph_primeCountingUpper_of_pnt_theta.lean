-- Prove2me | Theorems.hex_f2.hex_53.Thm_FactorialHypergraph_primeCountingUpper_of_pnt_theta
-- name    : FactorialHypergraph.primeCountingUpper_of_pnt_theta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:10:05.729905+00:00
-- url     : https://prove2.me/theorems/f253ad38-5427-534b-b51f-11c7662d8185
-- title:
--   Factorial Hypergraph: prime Counting Upper of pnt theta
-- statement:
--   **CONDITIONAL** on the Prime Number Theorem in the `θ`-form: the field
--   `LargePrimeInputs.primeCountingUpper`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L361-L364
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L361-L364

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.primeCountingUpper_of_pnt_theta (h : Tendsto (fun x : ℝ => θ x / x) atTop (nhds 1)) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y := by sorry
