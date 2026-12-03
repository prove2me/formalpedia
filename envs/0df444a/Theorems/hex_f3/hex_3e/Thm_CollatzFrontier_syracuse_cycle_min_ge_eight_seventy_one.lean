-- Prove2me | Theorems.hex_f3.hex_3e.Thm_CollatzFrontier_syracuse_cycle_min_ge_eight_seventy_one
-- name    : CollatzFrontier.syracuse_cycle_min_ge_eight_seventy_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T03:09:37.253353+00:00
-- url     : https://prove2.me/theorems/f33e2e6b-2b1a-5cff-8ae9-c78e3cd12002
-- title:
--   A nontrivial cycle minimum is at least 871
-- statement:
--   All candidates 3 mod 4 from 267 to 867 have kernel-checked Syracuse trajectories falling below themselves, so the cycle minimum is ≥871.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 871: every candidate 3 mod 4 below 871 has a kernel-checked iterate below itself. -/
theorem syracuse_cycle_min_ge_eight_seventy_one (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 871 ≤ m := by sorry
end CollatzFrontier
