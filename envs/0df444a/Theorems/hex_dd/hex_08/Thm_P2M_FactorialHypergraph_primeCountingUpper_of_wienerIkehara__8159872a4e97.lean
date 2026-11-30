-- Prove2me | Theorems.hex_dd.hex_08.Thm_P2M_FactorialHypergraph_primeCountingUpper_of_wienerIkehara__8159872a4e97
-- name    : P2M_FactorialHypergraph_primeCountingUpper_of_wienerIkehara__8159872a4e97
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:09.194126+00:00
-- url     : https://prove2.me/theorems/dd088f21-331c-5210-8a14-b08c3727fb1e
-- title:
--   P2 M Factorial Hypergraph prime Counting Upper of wiener Ikehara  8159872a4e97: P2 M Factorial Hypergraph prime Counting Upper of wiener Ikehara  8159872a4e97
-- statement:
--   The same statement as `primeCountingUpper_of_wienerIkehara`, with the Wiener–Ikehara
--   hypothesis written out inline rather than through the abbreviation
--   `WienerIkeharaTheorem`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L349-L357
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L349-L357

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem P2M_FactorialHypergraph_primeCountingUpper_of_wienerIkehara__8159872a4e97
    (hWI : ∀ (f : ℕ → ℝ) (A : ℝ) (F : ℂ → ℂ), (∀ n, 0 ≤ f n) →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s) →
      Set.EqOn F (fun s => LSeries (fun n => (f n : ℂ)) s - (A : ℂ) / (s - 1)) {s | 1 < s.re} →
      ContinuousOn F {s | 1 ≤ s.re} →
      Filter.Tendsto (fun x : ℝ => (∑ n ∈ Finset.range ⌊x⌋₊, f n) / x) atTop (nhds A)) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y := by sorry

alias «FactorialHypergraph».«primeCountingUpper_of_wienerIkehara'» := P2M_FactorialHypergraph_primeCountingUpper_of_wienerIkehara__8159872a4e97
