-- Prove2me | Theorems.hex_ff.hex_00.Thm_FactorialHypergraph_sq_le_fq
-- name    : FactorialHypergraph.sq_le_fq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:49:13.669279+00:00
-- url     : https://prove2.me/theorems/ff00e31a-17ab-561f-ba55-4b34861f5341
-- title:
--   Factorial Hypergraph: sq le fq
-- statement:
--   The Factorial Hypergraph construction uses the sq le fq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L151-L151
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L151-L151

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sq_le_fq (i : ℕ) : i ^ 2 ≤ fq i := by sorry
