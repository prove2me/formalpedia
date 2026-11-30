-- Prove2me | Theorems.hex_e6.hex_e6.Thm_FactorialHypergraph_AnalyticInputs_of_wienerIkehara
-- name    : FactorialHypergraph.AnalyticInputs.of_wienerIkehara
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:47.329325+00:00
-- url     : https://prove2.me/theorems/e6e6a665-1610-4fde-b19f-09ccccce7115
-- title:
--   Analytic Inputs: of wiener Ikehara
-- statement:
--   **CONDITIONAL on Wiener–Ikehara and on the sieve estimate (A3)**: the full bundle
--   `AnalyticInputs`.  (A1) is unconditional (`PrimeSupply.lean`), (A2) needs only the
--   `π`-bound, and (A3) is untouched by this file.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L61-L67
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L61-L67

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.AnalyticInputs.of_wienerIkehara (hWI : WienerIkeharaTheorem)
    (h3 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2)) :
    AnalyticInputs := by sorry
