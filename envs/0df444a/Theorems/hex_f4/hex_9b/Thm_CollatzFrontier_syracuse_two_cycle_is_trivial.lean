-- Prove2me | Theorems.hex_f4.hex_9b.Thm_CollatzFrontier_syracuse_two_cycle_is_trivial
-- name    : CollatzFrontier.syracuse_two_cycle_is_trivial
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:09:51.206508+00:00
-- url     : https://prove2.me/theorems/f49b4de4-8f74-57d7-b610-b1a7c343b847
-- title:
--   There is no nontrivial Syracuse 2-cycle
-- statement:
--   There is no nontrivial Syracuse cycle of period 2. Take the smaller of the two states as the minimum; its valuation is 1 and the other state has valuation at least 2. Writing the two exact step equations `2y = 3m+1` and `2^v m = 3y+1` yields `(2^{v+1}-9)m = 5`; for v = 2, 3 or ≥4 this has no odd positive solution m > 1. Kernel-checked, no enumeration.
-- source:
--   Exact arithmetic of two consecutive Syracuse steps plus minimality.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- If `syracuseStep^[2] m = m` with m odd and positive, then m = 1. Choosing the smaller of the two states as a minimum forces valuations 1 and ≥2, and the two exact step equations give `(2^{v+1} - 9)m = 5`, impossible for odd positive m > 1. -/
theorem syracuse_two_cycle_is_trivial (m : ℕ) (hm : 0 < m) (hmodd : Odd m)
    (hcyc : syracuseStep^[2] m = m) : m = 1 := by sorry
end CollatzFrontier
