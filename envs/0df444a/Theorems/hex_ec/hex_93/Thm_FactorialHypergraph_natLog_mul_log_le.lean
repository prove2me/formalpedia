-- Prove2me | Theorems.hex_ec.hex_93.Thm_FactorialHypergraph_natLog_mul_log_le
-- name    : FactorialHypergraph.natLog_mul_log_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:53:10.118283+00:00
-- url     : https://prove2.me/theorems/ec9350ed-e43e-4953-9304-388d0063a8e6
-- title:
--   Factorial Hypergraph: nat Log mul log le
-- statement:
--   The elementary bound `log_p f(N) · log p ≤ 3 log N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L303-L325
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L303-L325

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.natLog_mul_log_le {p N : ℕ} (hp : p.Prime) (hN : 4 ≤ N) :
    ((Nat.log p (fq N) : ℕ) : ℝ) * Real.log p ≤ 3 * Real.log N := by sorry
