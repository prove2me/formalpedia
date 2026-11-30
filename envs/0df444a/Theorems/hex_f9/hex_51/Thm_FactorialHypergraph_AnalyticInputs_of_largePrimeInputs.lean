-- Prove2me | Theorems.hex_f9.hex_51.Thm_FactorialHypergraph_AnalyticInputs_of_largePrimeInputs
-- name    : FactorialHypergraph.AnalyticInputs.of_largePrimeInputs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:41.929124+00:00
-- url     : https://prove2.me/theorems/f951f7a1-2db3-5e46-9ec5-e5109a074235
-- title:
--   Analytic Inputs: of large Prime Inputs
-- statement:
--   Since (A1) is proved in `PrimeSupply.lean` and (A2) follows from `LargePrimeInputs`,
--   a bundle of analytic inputs now only needs `LargePrimeInputs` and (A3).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L732-L738
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L732-L738

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.AnalyticInputs.of_largePrimeInputs (h : LargePrimeInputs)
    (h3 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2)) :
    AnalyticInputs := by sorry
