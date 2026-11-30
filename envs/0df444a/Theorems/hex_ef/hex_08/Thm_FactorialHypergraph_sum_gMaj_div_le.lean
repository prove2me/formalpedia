-- Prove2me | Theorems.hex_ef.hex_08.Thm_FactorialHypergraph_sum_gMaj_div_le
-- name    : FactorialHypergraph.sum_gMaj_div_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:32.656409+00:00
-- url     : https://prove2.me/theorems/ef08b548-ff18-539b-9322-cef03efdd5e6
-- title:
--   Factorial Hypergraph: sum g Maj div le
-- statement:
--   **UNCONDITIONAL.**  (The Mertens/`χ₅` input it uses, `sum_inv_primes_chi5`, is proved
--   unconditionally in `FactorialHypergraph/MertensSecond.lean`; this docstring previously said
--   "CONDITIONAL", which was stale.)
--   `∑_{m ≤ N} R(m) h(m)/m ≪ 1 + log N`, uniformly in `N ≥ 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L303-L387
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L303-L387

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sum_gMaj_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, gMaj m / (m : ℝ) ≤ C * (1 + Real.log N) := by sorry
