-- Prove2me | Theorems.hex_fb.hex_db.Thm_LefebvreLemmas_alg_det_sq_add_one_nonneg
-- name    : LefebvreLemmas.alg_det_sq_add_one_nonneg
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.656716+00:00
-- url     : https://prove2.me/theorems/fbdb580b-2319-5ee2-bf1f-fee503530036
-- title:
--   Det sq add one nonneg
-- statement:
--   For every real square matrix $A$, $\det(A^2 + I) \ge 0$. (Over $\mathbb{C}$,
--   $A^2 + I = (A + iI)(A - iI)$ and $\det(A - iI) = \overline{\det(A + iI)}$, so $\det(A^2+I) = |\det(A+iI)|^2$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical linear-algebra exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_det_sq_add_one_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    0 ≤ (A * A + 1).det := by sorry
end LefebvreLemmas
