-- Prove2me | Theorems.hex_fa.hex_d4.Thm_WernerNondistill_corollary_10_2
-- name    : WernerNondistill.corollary_10_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:28.924377+00:00
-- url     : https://prove2.me/theorems/fad4aef6-aaf3-59f6-bc39-f96d369bd3bf
-- title:
--   Corollary 10.2 — sharp $4\times4$ Kronecker-sum inequality with constant 2, attained
-- statement:
--   For traceless $A,B\in M_4(\mathbb C)$,
--   $$s_1(A\otimes I_4+I_4\otimes B)^2+s_2(A\otimes I_4+I_4\otimes B)^2\le2\big(\|A\|_2^2+\|B\|_2^2\big),$$
--   and equality holds for some traceless $(A,B)\ne(0,0)$.
--
--   Differences from the source:
--   - reading: The constant is attained → equality for some traceless pair (A, B) ≠ (0, 0); reason: (0, 0) attains equality trivially; the proof's example A = B = ¼ diag(1, −1, 0, 0) is nonzero
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Corollary 10.2, p. 19

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 10.2, p. 19: "(Sharp 4 × 4 Kronecker-sum inequality). For traceless
`A, B ∈ M_4(ℂ)`, `s1(A ⊗ I4 + I4 ⊗ B)² + s2(A ⊗ I4 + I4 ⊗ B)² ≤ 2(‖A‖₂² + ‖B‖₂²)` (101). The constant
is attained."

"Attained" is read with a nonzero pair `(A, B)` (the proof's `A = B = ¼ diag(1, −1, 0, 0)`).
-/

open Matrix

namespace WernerNondistill

/-- **Corollary 10.2.** For traceless `A, B ∈ M_4(ℂ)`,
`s1(A ⊗ I₄ + I₄ ⊗ B)² + s2(A ⊗ I₄ + I₄ ⊗ B)² ≤ 2(‖A‖₂² + ‖B‖₂²)`, with equality for some traceless
`(A, B) ≠ (0, 0)`. -/
theorem corollary_10_2 :
    (∀ A B : Matrix (Fin 4) (Fin 4) ℂ, A.trace = 0 → B.trace = 0 →
      kyFan2Sq (kronSum A B) ≤ 2 * (frobSq A + frobSq B)) ∧
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A.trace = 0 ∧ B.trace = 0 ∧ (A ≠ 0 ∨ B ≠ 0) ∧
      kyFan2Sq (kronSum A B) = 2 * (frobSq A + frobSq B) := by sorry

end WernerNondistill
