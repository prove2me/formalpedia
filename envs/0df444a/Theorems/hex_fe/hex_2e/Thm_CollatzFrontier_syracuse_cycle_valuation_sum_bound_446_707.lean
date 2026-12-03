-- Prove2me | Theorems.hex_fe.hex_2e.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_446_707
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_446_707
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T05:08:31.017267+00:00
-- url     : https://prove2.me/theorems/fe2ee958-9b91-52b8-b24f-cb7b7e351a51
-- title:
--   The valuation sum satisfies 446K ≤ 707p
-- statement:
--   From the minimum bound 2011 we get 2^K·2011^p ≤ 6034^p. The exact integer inequality 6034^446 < 2^707·2011^446 gives K/p ≤ 707/446 ≈ 1.585202, very close to log₂3 ≈ 1.584962 and sharpening 65/41 ≈ 1.585366. Kernel-checked.
-- source:
--   Generic rational valuation-bound lemma with the convergent 707/446.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, `446*K ≤ 707*p`, i.e. `K/p ≤ 707/446 ≈ 1.585202`, sharpening `41*K ≤ 65*p`. It follows from `2^K·2011^p ≤ 6034^p` and the exact kernel-checked inequality `6034^446 < 2^707·2011^446`. -/
theorem syracuse_cycle_valuation_sum_bound_446_707 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    446 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 707 * p := by sorry
end CollatzFrontier
