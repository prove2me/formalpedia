-- Prove2me | Theorems.hex_f5.hex_27.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_967_1363
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_967_1363
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T13:54:26.083423+00:00
-- url     : https://prove2.me/theorems/f527062a-e481-558b-a732-ae5210f6ddd4
-- title:
--   Valuation-two states satisfy 967B ≤ 1363A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 2330K ≤ 3693p gives 1363A ≥ 967B + 3297C, hence 967B ≤ 1363A: B/A ≤ 1363/967 ≈ 1.40951, improving 1614/1145 ≈ 1.40961. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 2330/3693 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 6000
set_option maxRecDepth 1000000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `967*B ≤ 1363*A`, improving `1145*B ≤ 1614*A`. -/
theorem syracuse_cycle_valuation_two_bound_967_1363 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    967 * B ≤ 1363 * A := by sorry
end CollatzFrontier
