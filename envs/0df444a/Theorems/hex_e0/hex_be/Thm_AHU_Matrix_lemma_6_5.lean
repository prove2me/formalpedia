-- Prove2me | Theorems.hex_e0.hex_be.Thm_AHU_Matrix_lemma_6_5
-- name    : AHU.Matrix.lemma_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:16.852304+00:00
-- url     : https://prove2.me/theorems/e0be103c-f41e-5792-9734-5e6bfbed4bfc
-- title:
--   Lemma 6.5 — block inverse of [A₁₁ A₁₂; A₂₁ A₂₂] through Δ = A₂₂ − A₂₁A₁₁⁻¹A₁₂ (6.3)
-- statement:
--   Let the square matrix $A$ over a field be partitioned as $\begin{bmatrix}A_{11}&A_{12}\\A_{21}&A_{22}\end{bmatrix}$, $A_{11}$ of size $k\times k$ and $A_{22}$ of size $l\times l$. Suppose $A_{11}^{-1}$ exists, define $\Delta=A_{22}-A_{21}A_{11}^{-1}A_{12}$ and assume $\Delta^{-1}$ exists. Then $A^{-1}$ exists and
--   $$A^{-1}=\begin{bmatrix}A_{11}^{-1}+A_{11}^{-1}A_{12}\Delta^{-1}A_{21}A_{11}^{-1} & -A_{11}^{-1}A_{12}\Delta^{-1}\\ -\Delta^{-1}A_{21}A_{11}^{-1} & \Delta^{-1}\end{bmatrix}. \quad(6.3)$$
--   The Lean statement says that $A$ times the displayed matrix $X$ is the identity, and that $A^{-1}=X$.
--
--   Differences from the source:
--   - encoding: 'A₁₁⁻¹ exists', 'Δ⁻¹ exists' → det A₁₁ ≠ 0, det Δ ≠ 0; reason: over a field a square matrix has an inverse iff its determinant is nonzero (p. 229); same instances
--   - encoding: A⁻¹ = (6.3) → A · X = 1 ∧ A⁻¹ = X, X the matrix (6.3); reason: Mathlib's A⁻¹ is 0 for a singular A, so the existence of the inverse that the equation asserts is stated separately through the book's definition A A⁻¹ = Iₙ (p. 228); same content
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 6.5, p. 232

import Mathlib
import Definitions.hex_49.hex_ee.Def_AHU_Matrix_schurComplement

namespace AHU.Matrix

/-- Lemma 6.5 (p. 232), Aho, Hopcroft & Ullman (1974): let the square matrix `A` over a field be
partitioned as `[A₁₁ A₁₂; A₂₁ A₂₂]` with `A₁₁` of size `k × k` and `A₂₂` of size `l × l`. Suppose
`A₁₁⁻¹` exists, define `Δ = A₂₂ − A₂₁ A₁₁⁻¹ A₁₂` and assume `Δ⁻¹` exists. Then `A⁻¹` exists and
equals
`[A₁₁⁻¹ + A₁₁⁻¹ A₁₂ Δ⁻¹ A₂₁ A₁₁⁻¹, −A₁₁⁻¹ A₁₂ Δ⁻¹; −Δ⁻¹ A₂₁ A₁₁⁻¹, Δ⁻¹]` (6.3):
the displayed matrix `X` satisfies `A X = I` (the defining property of `A⁻¹`, p. 228), and
Mathlib's `A⁻¹` is `X`. -/
theorem lemma_6_5 {K : Type*} [Field K] {k l : ℕ}
    (A : _root_.Matrix (Fin (k + l)) (Fin (k + l)) K)
    (h11 : (blk11 A).det ≠ 0) (hΔ : (schurComplement A).det ≠ 0) :
    A * assemble ((blk11 A)⁻¹ + (blk11 A)⁻¹ * blk12 A * (schurComplement A)⁻¹ * blk21 A * (blk11 A)⁻¹)
        (-((blk11 A)⁻¹ * blk12 A * (schurComplement A)⁻¹))
        (-((schurComplement A)⁻¹ * blk21 A * (blk11 A)⁻¹))
        (schurComplement A)⁻¹ = 1 ∧
    A⁻¹ = assemble ((blk11 A)⁻¹ + (blk11 A)⁻¹ * blk12 A * (schurComplement A)⁻¹ * blk21 A * (blk11 A)⁻¹)
        (-((blk11 A)⁻¹ * blk12 A * (schurComplement A)⁻¹))
        (-((schurComplement A)⁻¹ * blk21 A * (blk11 A)⁻¹))
        (schurComplement A)⁻¹ := by sorry

end AHU.Matrix
