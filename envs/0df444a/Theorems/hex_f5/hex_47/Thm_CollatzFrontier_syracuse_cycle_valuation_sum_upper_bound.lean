-- Prove2me | Theorems.hex_f5.hex_47.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_upper_bound
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_upper_bound
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:00:25.85036+00:00
-- url     : https://prove2.me/theorems/f5479ac4-6c00-58c7-a9a1-8abb27f1fd3c
-- title:
--   A nontrivial cycle has mean valuation at most 7/4
-- statement:
--   Every state x of a nontrivial Syracuse cycle is odd and at least 3, so 3(3x+1) ≤ 10x. Multiplying around the cycle and using the exact product identity ∏(3x+1)=2^K∏x gives 3^p·2^K ≤ 10^p. Raising to the fourth power, 81^p·16^K ≤ 10000^p. If 4K > 7p then 16^K > 128^p = 2^{7p}, forcing 10368^p < 10000^p, impossible. Hence K ≤ 7p/4.
-- source:
--   Exact cycle product identity with sharp pointwise bounds; no enumeration.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- For a nontrivial Syracuse cycle of period p, let K be the sum of `v₂(3x+1)` over its states. Then `4 * K ≤ 7 * p`, i.e. the mean valuation is at most 7/4. From `3(3x+1) ≤ 10x` at every state (each state is odd and at least 3) and the exact product identity; no enumeration. -/
theorem syracuse_cycle_valuation_sum_upper_bound (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    4 * K ≤ 7 * p := by sorry
end CollatzFrontier
