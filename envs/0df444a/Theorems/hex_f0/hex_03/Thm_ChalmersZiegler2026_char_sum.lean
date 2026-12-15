-- Prove2me | Theorems.hex_f0.hex_03.Thm_ChalmersZiegler2026_char_sum
-- name    : ChalmersZiegler2026.char_sum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:28:39.375222+00:00
-- url     : https://prove2.me/theorems/f0036d3f-42c7-5ddd-9dc3-d629a6d86f33
-- title:
--   Half the characters separate two points
-- statement:
--   For x != y in V = (Z/2)^n, sum over b in V of (chi_b(x) - chi_b(y))^2 = 2N with N = 2^n.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Section 2

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem char_sum {n : ℕ} (x y : Fin n → ZMod 2) (hxy : x ≠ y) :
    ∑ b : Fin n → ZMod 2, (binChar b x - binChar b y) ^ 2 = 2 * 2 ^ n := by
  sorry

end ChalmersZiegler2026
