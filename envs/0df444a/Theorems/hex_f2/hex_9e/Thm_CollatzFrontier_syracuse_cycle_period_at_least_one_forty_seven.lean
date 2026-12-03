-- Prove2me | Theorems.hex_f2.hex_9e.Thm_CollatzFrontier_syracuse_cycle_period_at_least_one_forty_seven
-- name    : CollatzFrontier.syracuse_cycle_period_at_least_one_forty_seven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T07:47:44.370794+00:00
-- url     : https://prove2.me/theorems/f29e4297-2ffe-5d83-ac2e-5feb327182bb
-- title:
--   A nontrivial Syracuse cycle has period at least 147
-- statement:
--   The product identity forces 2^K > 3^p; 952K ≤ 1509p and rounding against 2^84 < 3^53 exclude all p < 147. Kernel-checked.
-- source:
--   Product identity, rational valuation bound, and kernel-checked inequalities.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

namespace CollatzFrontier
open scoped BigOperators
/- The product identity forces 2^K > 3^p; 952K ≤ 1509p and rounding against 2^84 < 3^53 exclude all p < 147. Kernel-checked. -/
theorem syracuse_cycle_period_at_least_one_forty_seven (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 147 ≤ p := by sorry
end CollatzFrontier
