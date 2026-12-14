-- Prove2me | Theorems.hex_e4.hex_e1.Thm_Tarlowski2026_c_b_sub_two
-- name    : Tarlowski2026.c_b_sub_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:15:26.064109+00:00
-- url     : https://prove2.me/theorems/e4e1d28f-9311-51ba-a389-18b1260d48ff
-- title:
--   For b >= 5, c_(b-2) = 2/b < 1/2
-- statement:
--   For b >= 5, mu_(b-2)(N) = 2/b, which is below 1/2.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Proof of Theorem 1.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem c_b_sub_two (b : ℕ) (hb : 5 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    H (b - 2) 0 = 2 / b ∧ H (b - 2) 0 < 1 / 2 := by
  sorry

end Tarlowski2026
