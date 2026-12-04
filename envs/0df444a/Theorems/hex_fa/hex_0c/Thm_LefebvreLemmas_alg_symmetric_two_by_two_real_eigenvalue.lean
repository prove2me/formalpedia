-- Prove2me | Theorems.hex_fa.hex_0c.Thm_LefebvreLemmas_alg_symmetric_two_by_two_real_eigenvalue
-- name    : LefebvreLemmas.alg_symmetric_two_by_two_real_eigenvalue
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:50.344717+00:00
-- url     : https://prove2.me/theorems/fa0c82f5-4603-54f2-b879-eddec3b3e31d
-- title:
--   Symmetric two by two real eigenvalue
-- statement:
--   Every real symmetric $2 \times 2$ matrix $A = \begin{pmatrix} a & b \\ b & d \end{pmatrix}$ has a real eigenvalue:
--   $\mu = \tfrac{1}{2}\big(a + d + \sqrt{(a-d)^2 + 4b^2}\big)$ satisfies $\det(A - \mu I) = 0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (the 2x2 case of the spectral theorem; standard exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_symmetric_two_by_two_real_eigenvalue (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.transpose = A) :
    ∃ μ : ℝ, (A - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by sorry
end LefebvreLemmas
