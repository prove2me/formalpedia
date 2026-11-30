-- Prove2me | Theorems.hex_e7.hex_44.Thm_FactorialHypergraph_logProd_upper
-- name    : FactorialHypergraph.logProd_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:54:26.849722+00:00
-- url     : https://prove2.me/theorems/e7443fbe-1a12-5e55-b3e2-0fee66929c2e
-- title:
--   Factorial Hypergraph: log Prod upper
-- statement:
--   **Upper bound for `log Q_N`.**  `log ∏_{i ∈ E_N} f(i) ≤ N log N + (C+16) N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L328-L454
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L328-L454

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.logProd_upper {C : ℝ}
    (hC : ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / ((p : ℝ) - 1) ≤ Real.log N + C)
    {N : ℕ} (hN : 4 ≤ N) (hlog : 1 ≤ Real.log N)
    (hpi : ((primesLE N).card : ℝ) ≤ 2 * (N : ℝ) / Real.log N) :
    ∑ i ∈ smoothSet N, Real.log (fq i) ≤ (N : ℝ) * Real.log N + (C + 16) * N := by sorry
