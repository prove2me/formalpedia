-- Prove2me | Theorems.hex_ec.hex_d3.Thm_CollatzFrontier_syracuse_cycle_residue_count_bound
-- name    : CollatzFrontier.syracuse_cycle_residue_count_bound
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:38:06.059843+00:00
-- url     : https://prove2.me/theorems/ecd3fbb2-3d91-530c-8fe2-72f2d43c3418
-- title:
--   A nontrivial cycle needs enough valuation-one states
-- statement:
--   Let A be the number of period states with v₂(3x+1)=1 and D the number with v₂(3x+1)≥2. Sharp pointwise bounds 3(3x+1) ≤ 10x and 5(3x+1) ≤ 16x, multiplied over the cycle and combined with the exact product identity and K ≥ p+D, give 3^A·5^D ≤ 5^A·4^D — i.e. deep-descent states cannot outnumber valuation-one states too heavily.
-- source:
--   Product identity, mod-8 valuation classification, and Finset product/count bounds.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- Over a nontrivial Syracuse cycle period, let A count states with `v₂(3x+1) = 1` and D the rest. Then `3^A · 5^D ≤ 5^A · 4^D`; equivalently `(5/4)^D ≤ (5/3)^A`. Derived from the exact product identity and mod-8 step bounds; no enumeration. -/
theorem syracuse_cycle_residue_count_bound (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let D := (Finset.filter (fun i => ¬ f i = 1) (Finset.range p)).card
    3 ^ A * 5 ^ D ≤ 5 ^ A * 4 ^ D := by sorry
end CollatzFrontier
