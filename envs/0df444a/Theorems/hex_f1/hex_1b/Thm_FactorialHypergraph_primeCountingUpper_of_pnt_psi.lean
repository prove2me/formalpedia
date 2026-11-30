-- Prove2me | Theorems.hex_f1.hex_1b.Thm_FactorialHypergraph_primeCountingUpper_of_pnt_psi
-- name    : FactorialHypergraph.primeCountingUpper_of_pnt_psi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:20.142077+00:00
-- url     : https://prove2.me/theorems/f11b745d-32ec-5cbc-ae1a-02828679f0d4
-- title:
--   Factorial Hypergraph: prime Counting Upper of pnt psi
-- statement:
--   **CONDITIONAL** on the Prime Number Theorem in the `ψ`-form: the field
--   `LargePrimeInputs.primeCountingUpper`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L368-L371
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L368-L371

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.primeCountingUpper_of_pnt_psi (h : Tendsto (fun x : ℝ => ψ x / x) atTop (nhds 1)) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y := by sorry
