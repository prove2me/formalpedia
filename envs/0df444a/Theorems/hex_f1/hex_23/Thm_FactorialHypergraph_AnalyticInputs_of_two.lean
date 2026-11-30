-- Prove2me | Theorems.hex_f1.hex_23.Thm_FactorialHypergraph_AnalyticInputs_of_two
-- name    : FactorialHypergraph.AnalyticInputs.of_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:38:37.261264+00:00
-- url     : https://prove2.me/theorems/f1232aca-262a-5ff8-8b5a-3b51b2be9440
-- title:
--   Analytic Inputs: of two
-- statement:
--   Since the prime supply (A1) is now proved unconditionally, a bundle of analytic inputs
--   only requires the two remaining inputs (A2) and (A3).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L226-L233
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L226-L233

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.AnalyticInputs.of_two
    (h2 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ))
    (h3 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2)) :
    AnalyticInputs := by sorry
