-- Prove2me | Theorems.hex_e0.hex_c5.Thm_LefebvreLemmas_alg_two_by_two_real_sq_neg_one
-- name    : LefebvreLemmas.alg_two_by_two_real_sq_neg_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.09836+00:00
-- url     : https://prove2.me/theorems/e0c5f3d6-e9f4-5237-b400-c050ef5e878c
-- title:
--   Two by two real sq neg one
-- statement:
--   If a real $2 \times 2$ matrix $A$ satisfies $A^2 = -I$, then $\operatorname{tr} A = 0$ and $\det A = 1$.
--   (If $\operatorname{tr} A \neq 0$, the off-diagonal entries vanish and $a_{11}^2 = -1$, impossible over $\mathbb{R}$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard exercise on complex structures on the real plane).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_two_by_two_real_sq_neg_one (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A * A = -1) : A.trace = 0 ∧ A.det = 1 := by sorry
end LefebvreLemmas
