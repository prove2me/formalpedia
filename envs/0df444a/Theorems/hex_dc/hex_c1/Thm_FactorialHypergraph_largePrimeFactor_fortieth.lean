-- Prove2me | Theorems.hex_dc.hex_c1.Thm_FactorialHypergraph_largePrimeFactor_fortieth
-- name    : FactorialHypergraph.largePrimeFactor_fortieth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:17.191591+00:00
-- url     : https://prove2.me/theorems/dcc1f5e5-4ddb-5db2-b5d1-868dbf909828
-- title:
--   Factorial Hypergraph: large Prime Factor fortieth
-- statement:
--   **UNCONDITIONAL.**  The analytic input (A2) in the form used downstream, i.e. the field
--   `AnalyticInputs.largePrimeFactor`, with the threshold constant `40`:
--   `#{1 ≤ i ≤ N : P⁺(f(i)) > (1/40) i log i} ≥ N/5` for all large `N`.
--
--   Only the unconditional prime-counting bound `π(y) ≤ 2 y/log y` (`primeCountingUpper_two`,
--   from mathlib's `θ(x) ≤ (log 4) x`) and the project's unconditional Mertens estimate
--   `mertensRoots_unconditional` are used; no Tauberian theorem and no form of the prime number
--   theorem.  The numerical check is `2κ/c = 2·2/40 = 0.1 ≤ 0.27`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L94-L99
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L94-L99

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.largePrimeFactor_fortieth :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) := by sorry
