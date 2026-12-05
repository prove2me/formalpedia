-- Prove2me | Definitions.hex_50.hex_f3.Def_QIT_Util_BlockMatrix
-- name    : QIT_Util_BlockMatrix
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:14.157764+00:00
-- url     : https://prove2.me/theorems/50f3000e-0844-5427-8b55-82462a45608c
-- title:
--   Two-by-two block matrix helpers
-- statement:
--   Small wrappers for the `Sum`-indexed `2 × 2` block decomposition used by the
--   positive/negative spectral split. Trace-norm and matrix-square-root
--   specializations live in `QIT.States.TraceNorm.BlockMatrix`.
--
--   The upper-left block of a matrix indexed by `α ⊕ β`. The upper-right block of a matrix indexed by `α ⊕ β`. The lower-left block of a matrix indexed by `α ⊕ β`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/BlockMatrix.lean

import Definitions.hex_5f.hex_60.Def_QIT_Util_Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Two-by-two block matrix helpers

Small wrappers for the `Sum`-indexed `2 × 2` block decomposition used by the
positive/negative spectral split. Trace-norm and matrix-square-root
specializations live in `QIT.States.TraceNorm.BlockMatrix`.
-/


open scoped ComplexOrder MatrixOrder

namespace Matrix

universe u v

noncomputable section

variable {α : Type u} {β : Type v}

/-- The upper-left block of a matrix indexed by `α ⊕ β`. -/
def sumBlock11 (M : Matrix (Sum α β) (Sum α β) ℂ) : Matrix α α ℂ :=
  M.submatrix Sum.inl Sum.inl

/-- The upper-right block of a matrix indexed by `α ⊕ β`. -/
def sumBlock12 (M : Matrix (Sum α β) (Sum α β) ℂ) : Matrix α β ℂ :=
  M.submatrix Sum.inl Sum.inr

/-- The lower-left block of a matrix indexed by `α ⊕ β`. -/
def sumBlock21 (M : Matrix (Sum α β) (Sum α β) ℂ) : Matrix β α ℂ :=
  M.submatrix Sum.inr Sum.inl

/-- The lower-right block of a matrix indexed by `α ⊕ β`. -/
def sumBlock22 (M : Matrix (Sum α β) (Sum α β) ℂ) : Matrix β β ℂ :=
  M.submatrix Sum.inr Sum.inr

/-- Embed a matrix as the upper-left block of a `Sum`-indexed block matrix. -/
def sumBlockEmbed11 (A : Matrix α α ℂ) : Matrix (Sum α β) (Sum α β) ℂ :=
  Matrix.fromBlocks A 0 0 0

@[simp]
theorem sumBlock11_apply (M : Matrix (Sum α β) (Sum α β) ℂ) (i j : α) :
    sumBlock11 M i j = M (Sum.inl i) (Sum.inl j) :=
  rfl

@[simp]
theorem sumBlock12_apply (M : Matrix (Sum α β) (Sum α β) ℂ) (i : α) (j : β) :
    sumBlock12 M i j = M (Sum.inl i) (Sum.inr j) :=
  rfl

@[simp]
theorem sumBlock21_apply (M : Matrix (Sum α β) (Sum α β) ℂ) (i : β) (j : α) :
    sumBlock21 M i j = M (Sum.inr i) (Sum.inl j) :=
  rfl

@[simp]
theorem sumBlock22_apply (M : Matrix (Sum α β) (Sum α β) ℂ) (i j : β) :
    sumBlock22 M i j = M (Sum.inr i) (Sum.inr j) :=
  rfl

@[simp]
theorem sumBlock11_fromBlocks (A : Matrix α α ℂ) (B : Matrix α β ℂ)
    (C : Matrix β α ℂ) (D : Matrix β β ℂ) :
    sumBlock11 (Matrix.fromBlocks A B C D) = A := by
  ext i j
  rfl

@[simp]
theorem sumBlock22_fromBlocks (A : Matrix α α ℂ) (B : Matrix α β ℂ)
    (C : Matrix β α ℂ) (D : Matrix β β ℂ) :
    sumBlock22 (Matrix.fromBlocks A B C D) = D := by
  ext i j
  rfl

@[simp]
theorem sumBlockEmbed11_apply_inl_inl (A : Matrix α α ℂ) (i j : α) :
    sumBlockEmbed11 (β := β) A (Sum.inl i) (Sum.inl j) = A i j :=
  rfl

@[simp]
theorem sumBlockEmbed11_apply_inl_inr (A : Matrix α α ℂ) (i : α) (j : β) :
    sumBlockEmbed11 (β := β) A (Sum.inl i) (Sum.inr j) = 0 := by
  simp [sumBlockEmbed11]

@[simp]
theorem sumBlockEmbed11_apply_inr_inl (A : Matrix α α ℂ) (i : β) (j : α) :
    sumBlockEmbed11 (β := β) A (Sum.inr i) (Sum.inl j) = 0 := by
  simp [sumBlockEmbed11]

@[simp]
theorem sumBlockEmbed11_apply_inr_inr (A : Matrix α α ℂ) (i j : β) :
    sumBlockEmbed11 (β := β) A (Sum.inr i) (Sum.inr j) = 0 := by
  simp [sumBlockEmbed11]



/-- The trace of a block-diagonal `Sum` matrix is the sum of the diagonal-block
traces. -/
theorem trace_fromBlocks_diagonal [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (D : Matrix β β ℂ) :
    (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  classical
  simp [Matrix.trace]







/-- A block-diagonal matrix with positive semidefinite diagonal blocks is
positive semidefinite. -/
theorem fromBlocks_diagonal_posSemidef [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {D : Matrix β β ℂ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D : Matrix (Sum α β) (Sum α β) ℂ).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    cases i <;> cases j <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.IsHermitian.ext_iff.mp hA.isHermitian,
        Matrix.IsHermitian.ext_iff.mp hD.isHermitian]
  · intro x
    let xl : α → ℂ := fun i => x (Sum.inl i)
    let xr : β → ℂ := fun i => x (Sum.inr i)
    have hleft : 0 ≤ star xl ⬝ᵥ A.mulVec xl :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 xl
    have hright : 0 ≤ star xr ⬝ᵥ D.mulVec xr :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD).2 xr
    have hsum : 0 ≤ star xl ⬝ᵥ A.mulVec xl + star xr ⬝ᵥ D.mulVec xr :=
      add_nonneg hleft hright
    have hquad :
        star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D).mulVec x =
          star xl ⬝ᵥ A.mulVec xl + star xr ⬝ᵥ D.mulVec xr := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_fromBlocks, Matrix.dotProduct_block]
      simp [Matrix.dotProduct_mulVec, xl, xr]
      change
        Matrix.vecMul (star xl) A ⬝ᵥ xl + Matrix.vecMul (star xr) D ⬝ᵥ xr =
        Matrix.vecMul (star xl) A ⬝ᵥ xl + Matrix.vecMul (star xr) D ⬝ᵥ xr
      rfl
    simpa [hquad] using hsum







/-- Parallel sum in the asymmetric Schur-complement form used by the
Frank--Lieb route. For Hermitian `X`, this is the usual
`X : (Y) = X - X (X + Y)⁻¹ X`. -/
def parallelSum [Fintype α] [DecidableEq α] (X Y : QIT.CMatrix α) : QIT.CMatrix α :=
  X - X * (X + Y)⁻¹ * X









section AndoResolvent

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Ando's resolvent integrand for the tensorized parallel-sum route:
`A ⊗ I * (A ⊗ I + r • (I ⊗ B))⁻¹ * (I ⊗ B)`. -/
def andoResolventIntegrand
    (r : ℝ) (A : QIT.CMatrix a) (B : QIT.CMatrix b) : QIT.CMatrix (a × b) :=
  Matrix.kronecker A (1 : QIT.CMatrix b) *
    (Matrix.kronecker A (1 : QIT.CMatrix b) +
      r • Matrix.kronecker (1 : QIT.CMatrix a) B)⁻¹ *
    Matrix.kronecker (1 : QIT.CMatrix a) B











end AndoResolvent



end

end Matrix

namespace QIT

universe u



end QIT


