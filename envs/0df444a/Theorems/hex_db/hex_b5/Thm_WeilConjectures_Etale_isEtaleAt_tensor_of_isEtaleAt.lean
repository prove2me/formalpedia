-- Prove2me | Theorems.hex_db.hex_b5.Thm_WeilConjectures_Etale_isEtaleAt_tensor_of_isEtaleAt
-- name    : WeilConjectures.Etale.isEtaleAt_tensor_of_isEtaleAt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:27.32628+00:00
-- url     : https://prove2.me/theorems/dbb5c316-79d4-5ff0-9dfd-1ee6b7976508
-- title:
--   Étaleness at a point is stable under base change
-- statement:
--   For $B\to B_2$, $B\to C_1$ and a prime $P$ of $B_2\otimes_BC_1$: if $C_1$ is étale over $B$ at the contraction of $P$ to $C_1$, then $B_2\otimes_BC_1$ is étale over $B_2$ at $P$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped nonZeroDivisors TensorProduct

theorem WeilConjectures.Etale.isEtaleAt_tensor_of_isEtaleAt (B B₂ C₁ : Type) [CommRing B] [CommRing B₂] [CommRing C₁]
    [Algebra B B₂] [Algebra B C₁] (P : Ideal (B₂ ⊗[B] C₁)) [P.IsPrime]
    (h : Algebra.IsEtaleAt B (P.comap (Algebra.TensorProduct.includeRight (R := B) (A := B₂)
      (B := C₁)).toRingHom)) :
    Algebra.IsEtaleAt B₂ P := by sorry
