-- Prove2me | Theorems.hex_e2.hex_6e.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_third
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_third
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:15:21.262984+00:00
-- url     : https://prove2.me/theorems/e26ea857-de65-5a7b-92cc-5ff36b7dd4c7
-- title:
--   Valuation-one states occupy at least one third of a cycle
-- statement:
--   Every nontrivial Syracuse cycle has at least one third of its states in the v₂(3x+1)=1 class. The sharper count inequality B + 4C ≤ 2A together with p = A+B+C gives p = A+B+C ≤ A+(2A-4C)+C = 3A-3C ≤ 3A. This is close to optimal: the extreme pattern A=1, B=2, C=0 nearly saturates the valuation-word inequality (243 < 245).
-- source:
--   Density corollary of the Syracuse valuation-word count bounds.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle of period p, the number A of states with `v₂(3x+1) = 1` satisfies `p ≤ 3 * A`, improving the earlier `p ≤ 5A`. From `B + 4C ≤ 2A` and `p = A+B+C`; no enumeration. -/
theorem syracuse_cycle_valuation_one_density_third (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    p ≤ 3 * A := by sorry
end CollatzFrontier
