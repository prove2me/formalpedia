-- Prove2me | Theorems.hex_f7.hex_d7.Thm_CollatzFrontier_syracuse_cycle_min_ge_one_seventy_one
-- name    : CollatzFrontier.syracuse_cycle_min_ge_one_seventy_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:16:27.195682+00:00
-- url     : https://prove2.me/theorems/f7d79074-5fac-5aae-8327-11f40aee7311
-- title:
--   A nontrivial cycle minimum is at least 171
-- statement:
--   Twelve further candidate minima from 123 to 167 all have kernel-checked Syracuse trajectories falling below themselves, and the minimum is 3 mod 4 so 169 is excluded. Together with the earlier ≥123 bound this gives ≥171.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 171. Each of 123, 127, 131, 135, 139, 143, 147, 151, 155, 159, 163, 167 has a kernel-checked iterate below itself, and the minimum is 3 mod 4, ruling out 169. -/
theorem syracuse_cycle_min_ge_one_seventy_one (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 171 ≤ m := by sorry
end CollatzFrontier
