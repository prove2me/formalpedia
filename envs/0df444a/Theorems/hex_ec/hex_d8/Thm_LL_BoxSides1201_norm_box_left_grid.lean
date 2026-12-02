-- Prove2me | Theorems.hex_ec.hex_d8.Thm_LL_BoxSides1201_norm_box_left_grid
-- name    : LL_BoxSides1201.norm_box_left_grid
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T08:56:43.736991+00:00
-- url     : https://prove2.me/theorems/ecd85f46-407a-51d8-a2ff-ccee2fd7da94
-- title:
--   $|g| \le 2$ at four grid points of the left side of the box
-- statement:
--   Let $g(s) = (s-1)\zeta(s)$, extended to an entire function. For each natural number $k < 4$, $|g(\tfrac12 + \bigl(1 + (k+\tfrac12)\tfrac14\bigr) i)| \le 2$.
-- source:
--   Lab decomposition of explicit zeta bounds for H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897; Euler Maclaurin bounds after E. C. Titchmarsh, The Theory of the Riemann Zeta Function, Section 2.1

import Mathlib

open Real Complex

namespace LL_BoxSides1201
theorem norm_box_left_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1
      (1 / 2 + (1 + ((k : ℂ) + 1 / 2) * (1 / 4)) * I)‖ ≤ 2 := by sorry
end LL_BoxSides1201
