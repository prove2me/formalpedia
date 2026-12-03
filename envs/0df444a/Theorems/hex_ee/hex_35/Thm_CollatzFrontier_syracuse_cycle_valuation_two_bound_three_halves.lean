-- Prove2me | Theorems.hex_ee.hex_35.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_three_halves
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_three_halves
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:30:05.566135+00:00
-- url     : https://prove2.me/theorems/ee351b6d-a899-5706-a589-f21417fdf0c4
-- title:
--   Valuation-2 states are at most 3/2 as numerous as valuation-1 states
-- statement:
--   For a nontrivial Syracuse cycle, valuation-2 states are at most 3/2 as numerous as valuation-1 states, improving the earlier factor-3 bound. This follows from K ≥ A+2B+3C, 5K ≤ 8p and p = A+B+C, which yield 2B+7C ≤ 3A and hence 2B ≤ 3A.
-- source:
--   Corollary of the improved valuation-sum bounds.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle let A count states with `v₂(3x+1) = 1` and B count states with `v₂(3x+1) = 2`. Then `2 * B ≤ 3 * A`, improving `B ≤ 3A`. From `A + 2B + 3C ≤ K`, `5K ≤ 8p` and `p = A+B+C`; no enumeration. -/
theorem syracuse_cycle_valuation_two_bound_three_halves (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    2 * B ≤ 3 * A := by sorry
end CollatzFrontier
