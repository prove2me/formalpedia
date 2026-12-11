-- Prove2me | Theorems.hex_f4.hex_bd.Thm_AHU_Matrix_lemma_6_6
-- name    : AHU.Matrix.lemma_6_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:23.62948+00:00
-- url     : https://prove2.me/theorems/f4bdfa60-87d7-529f-819c-2f4eb79a60b3
-- title:
--   Lemma 6.6 — for nonsingular upper (lower) triangular A, A₁₁ and Δ are invertible upper (lower) triangular
-- statement:
--   If $A$ is a nonsingular upper (lower) triangular matrix over a field, partitioned as in Lemma 6.5 ($A_{11}$ the upper left $k\times k$ block, $A_{22}$ the lower right $l\times l$ block), then the matrices $A_{11}$ and $\Delta=A_{22}-A_{21}A_{11}^{-1}A_{12}$ have inverses and are nonsingular upper (lower) triangular. Both the upper and the lower case are stated.
--
--   Differences from the source:
--   - encoding: 'have inverses and are nonsingular' → IsUnit X ∧ det X ≠ 0 for X = A₁₁ and X = Δ; reason: IsUnit is the existence of a two-sided inverse; nonsingular is det ≠ 0 (p. 229)
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 6.6, p. 232

import Mathlib
import Definitions.hex_fd.hex_35.Def_AHU_Matrix_IsUpperTriangular
import Definitions.hex_49.hex_ee.Def_AHU_Matrix_schurComplement

namespace AHU.Matrix

/-- Lemma 6.6 (p. 232), Aho, Hopcroft & Ullman (1974): if `A` is a nonsingular upper (lower)
triangular matrix over a field, partitioned as in Lemma 6.5 (`A₁₁` the upper left `k × k` block),
then the matrices `A₁₁` and `Δ = A₂₂ − A₂₁ A₁₁⁻¹ A₁₂` of Lemma 6.5 have inverses and are
nonsingular upper (lower) triangular. Both the upper and the lower case are stated. -/
theorem lemma_6_6 {K : Type*} [Field K] {k l : ℕ}
    (A : _root_.Matrix (Fin (k + l)) (Fin (k + l)) K) (hA : A.det ≠ 0) :
    (IsUpperTriangular A →
      (IsUnit (blk11 A) ∧ (blk11 A).det ≠ 0 ∧ IsUpperTriangular (blk11 A)) ∧
      (IsUnit (schurComplement A) ∧ (schurComplement A).det ≠ 0 ∧
        IsUpperTriangular (schurComplement A))) ∧
    (IsLowerTriangular A →
      (IsUnit (blk11 A) ∧ (blk11 A).det ≠ 0 ∧ IsLowerTriangular (blk11 A)) ∧
      (IsUnit (schurComplement A) ∧ (schurComplement A).det ≠ 0 ∧
        IsLowerTriangular (schurComplement A))) := by sorry

end AHU.Matrix
