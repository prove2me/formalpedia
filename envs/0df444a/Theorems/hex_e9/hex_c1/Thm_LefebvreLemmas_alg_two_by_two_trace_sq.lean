-- Prove2me | Theorems.hex_e9.hex_c1.Thm_LefebvreLemmas_alg_two_by_two_trace_sq
-- name    : LefebvreLemmas.alg_two_by_two_trace_sq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.925594+00:00
-- url     : https://prove2.me/theorems/e9c1e2c6-fc39-57f9-9772-91bc0dd17fbf
-- title:
--   Two by two trace sq
-- statement:
--   For every $2 \times 2$ matrix $A$ over a commutative ring, $\operatorname{tr}(A^2) = (\operatorname{tr} A)^2 - 2\det A$
--   (Newton's identity $p_2 = e_1^2 - 2e_2$ for the eigenvalues).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (Newton's identities for 2x2 matrices).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_two_by_two_trace_sq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A * A).trace = A.trace ^ 2 - 2 * A.det := by sorry
end LefebvreLemmas
