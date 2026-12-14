-- Prove2me | Theorems.hex_fb.hex_2f.Thm_Tarlowski2026_theorem_1_1
-- name    : Tarlowski2026.theorem_1_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:12:13.250036+00:00
-- url     : https://prove2.me/theorems/fb2fa53b-916e-5da8-9a82-bed42216c94a
-- title:
--   Theorem 1.1: for b >= 3, c_t < 1/2 for infinitely many t and c_t > 1/2 for infinitely many t
-- statement:
--   For every base b >= 3 and the family of tails given by the recursion, infinitely many shifts t >= 1 have mu_t(N) = H_t(0) < 1/2 and infinitely many have mu_t(N) > 1/2.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Theorem 1.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem theorem_1_1 (b : ℕ) (hb : 3 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    {t : ℕ | 1 ≤ t ∧ H t 0 < 1 / 2}.Infinite ∧ {t : ℕ | 1 ≤ t ∧ 1 / 2 < H t 0}.Infinite := by
  sorry

end Tarlowski2026
