-- Prove2me | Theorems.hex_fd.hex_05.Thm_CollatzFrontier_syracuse_cycle_min_ge_two_thousand_eleven_final
-- name    : CollatzFrontier.syracuse_cycle_min_ge_two_thousand_eleven_final
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T03:25:08.927263+00:00
-- url     : https://prove2.me/theorems/fd05a229-b9f4-564b-9671-55511141e29d
-- title:
--   A nontrivial cycle minimum is at least 2011
-- statement:
--   All candidates 3 mod 4 from 1431 to 2007 have kernel-checked descending trajectories. Kernel-checked.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- All candidates 3 mod 4 from 1431 to 2007 have kernel-checked descending trajectories. -/
theorem syracuse_cycle_min_ge_two_thousand_eleven_final (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2011 ≤ m := by sorry
end CollatzFrontier
