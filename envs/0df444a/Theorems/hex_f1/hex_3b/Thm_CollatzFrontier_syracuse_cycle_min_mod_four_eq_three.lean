-- Prove2me | Theorems.hex_f1.hex_3b.Thm_CollatzFrontier_syracuse_cycle_min_mod_four_eq_three
-- name    : CollatzFrontier.syracuse_cycle_min_mod_four_eq_three
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:37:57.81861+00:00
-- url     : https://prove2.me/theorems/f13b4a27-fa85-57a8-8a0a-d9bab61bd534
-- title:
--   The minimum of a nontrivial Syracuse cycle is 3 mod 4
-- statement:
--   Let m be the smallest element of a nontrivial Syracuse cycle. Then m ≡ 3 (mod 4): the first iterate cannot be smaller than m, and an odd m > 1 strictly ascends exactly when m ≡ 3 mod 4.
-- source:
--   Corollary of the mod-4 ascent classification for Syracuse cycles.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- At the minimum of a nontrivial Syracuse cycle the first step cannot descend, so by the mod-4 classification the minimum is congruent to 3 mod 4. Structural corollary, no case enumeration. -/
theorem syracuse_cycle_min_mod_four_eq_three (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) (hmne : m ≠ 1) :
    m % 4 = 3 := by sorry
end CollatzFrontier
