-- Prove2me | Theorems.hex_f5.hex_ba.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_185_261
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_185_261
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T05:31:22.681862+00:00
-- url     : https://prove2.me/theorems/f5ba28e1-0c3c-43c2-9424-a739d26a14d3
-- title:
--   Valuation-two states satisfy 185B ≤ 261A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 446K ≤ 707p gives 261A ≥ 185B + 631C, hence 185B ≤ 261A: B/A ≤ 261/185 ≈ 1.4108, improving 24/17 ≈ 1.4118. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 446/707 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `185*B ≤ 261*A`, improving `17*B ≤ 24*A`. -/
theorem syracuse_cycle_valuation_two_bound_185_261 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    185 * B ≤ 261 * A := by sorry
end CollatzFrontier
