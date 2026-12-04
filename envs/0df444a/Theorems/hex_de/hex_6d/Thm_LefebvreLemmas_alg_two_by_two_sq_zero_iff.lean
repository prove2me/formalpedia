-- Prove2me | Theorems.hex_de.hex_6d.Thm_LefebvreLemmas_alg_two_by_two_sq_zero_iff
-- name    : LefebvreLemmas.alg_two_by_two_sq_zero_iff
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.809964+00:00
-- url     : https://prove2.me/theorems/de6d268f-8d08-581d-a3dd-4603875a500c
-- title:
--   Two by two sq zero iff
-- statement:
--   Let $K$ be a field and $A \in M_2(K)$. Then $A^2 = 0$ if and only if $\operatorname{tr} A = 0$ and
--   $\det A = 0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (consequence of the Cayley–Hamilton theorem for 2x2 matrices; standard exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_two_by_two_sq_zero_iff {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    A * A = 0 ↔ A.trace = 0 ∧ A.det = 0 := by sorry
end LefebvreLemmas
