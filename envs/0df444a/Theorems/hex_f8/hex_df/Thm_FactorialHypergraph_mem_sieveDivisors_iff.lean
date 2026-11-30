-- Prove2me | Theorems.hex_f8.hex_df.Thm_FactorialHypergraph_mem_sieveDivisors_iff
-- name    : FactorialHypergraph.mem_sieveDivisors_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:37.012823+00:00
-- url     : https://prove2.me/theorems/f8dfb13b-5b46-4d99-bf8a-3090513e0da7
-- title:
--   Factorial Hypergraph: mem sieve Divisors iff
-- statement:
--   **`d ∣ P` in the sense of the source.**  For a finite set `P` of primes, the Lean index
--   set `sieveDivisors P` of the remainder sum is exactly the set of divisors of `∏_{ℓ ∈ P} ℓ`,
--   i.e. the set of squarefree numbers all of whose prime factors lie in `P`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L55-L71
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L55-L71

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mem_sieveDivisors_iff {P : Finset ℕ} (hP : ∀ ℓ ∈ P, Nat.Prime ℓ) (d : ℕ) :
    d ∈ sieveDivisors P ↔ d ∣ ∏ ℓ ∈ P, ℓ := by sorry
