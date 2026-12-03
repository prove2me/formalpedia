-- Prove2me | Theorems.hex_e9.hex_43.Thm_CollatzFrontier_syracuse_cycle_deep_count_four_bound
-- name    : CollatzFrontier.syracuse_cycle_deep_count_four_bound
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:12:52.550409+00:00
-- url     : https://prove2.me/theorems/e943570d-336d-57bc-b578-6a5c01ca6bff
-- title:
--   Deep states are at most half as numerous as valuation-one states
-- statement:
--   For a nontrivial Syracuse cycle, with A, B, C counting states whose v₂(3x+1) is 1, 2, ≥3, the lower bound K ≥ A+2B+3C and the improved upper bound 3K ≤ 5p give 3(A+2B+3C) ≤ 5(A+B+C), i.e. B + 4C ≤ 2A. In particular C ≤ A/2 and B ≤ 2A — deep states are at most half as numerous as valuation-one states.
-- source:
--   Combination of K ≥ A+2B+3C with the unconditional 3K ≤ 5p bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle let A, B, C count states with `v₂(3x+1) = 1`, `= 2`, and `≥ 3`. Then `B + 4 * C ≤ 2 * A`. Combines `A + 2B + 3C ≤ K` with `3K ≤ 5p` and `p = A+B+C`; no enumeration. -/
theorem syracuse_cycle_deep_count_four_bound (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    B + 4 * C ≤ 2 * A := by sorry
end CollatzFrontier
