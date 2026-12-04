-- Prove2me | Theorems.hex_df.hex_3f.Thm_LefebvreLemmas_alg_trace_sq_le_card_mul_frobenius
-- name    : LefebvreLemmas.alg_trace_sq_le_card_mul_frobenius
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.63253+00:00
-- url     : https://prove2.me/theorems/df3f3a51-7894-5511-8a70-2fed6b918ca6
-- title:
--   Trace sq le card mul frobenius
-- statement:
--   For every real $n \times n$ matrix $A$,
--   $(\operatorname{tr} A)^2 \le n \operatorname{tr}(AA^{\mathsf T}) = n \sum_{i,j} a_{ij}^2$, i.e. $|\operatorname{tr} A| \le \sqrt{n}\,\|A\|_F$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (Cauchy–Schwarz applied to the diagonal; standard matrix inequality).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_trace_sq_le_card_mul_frobenius {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    A.trace ^ 2 ≤ Fintype.card n * (A * A.transpose).trace := by sorry
end LefebvreLemmas
