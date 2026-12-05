-- Prove2me | solution 1 for Matrix.parallelSum_concave_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:07:18.352059+00:00
-- url     : https://prove2.me/submissions/6feff175-7b0e-4934-a59d-4d54b3c3278e

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_61.hex_fd.Thm_Matrix_PosDef_convexCombination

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



















































/-- Hypograph block characterization for `parallelSum`.

Under the positive-definite lower-right block `X + Y`, `Z ≤ X : Y` is
equivalent to positivity of the Schur block
`[[X - Z, X], [X, X + Y]]`. -/
theorem le_parallelSum_iff_fromBlocks_posSemidef [Fintype α] [DecidableEq α]
    {X Y Z : QIT.CMatrix α} (hX : X.IsHermitian) (hXY : (X + Y).PosDef) :
    Z ≤ parallelSum X Y ↔
      (Matrix.fromBlocks (X - Z) X X (X + Y) : QIT.CMatrix (Sum α α)).PosSemidef := by
  classical
  letI : Invertible (X + Y) := hXY.isUnit.invertible
  rw [Matrix.le_iff]
  have hschur :
      (Matrix.fromBlocks (X - Z) X X (X + Y) : QIT.CMatrix (Sum α α)).PosSemidef ↔
        (X - Z - X * (X + Y)⁻¹ * X).PosSemidef := by
    simpa [hX.eq] using
      (Matrix.PosDef.fromBlocks₂₂ (X - Z) X (D := X + Y) hXY)
  rw [hschur]
  simp [parallelSum, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]



/-- Convex combinations preserve the Schur-block hypograph condition for
`parallelSum`. This is the block-PSD closure step behind concavity. -/
theorem fromBlocks_parallelSum_hypograph_convex_posSemidef [Fintype α] [DecidableEq α]
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : QIT.CMatrix α}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₁ :
      (Matrix.fromBlocks (X₁ - Z₁) X₁ X₁ (X₁ + Y₁) :
        QIT.CMatrix (Sum α α)).PosSemidef)
    (h₂ :
      (Matrix.fromBlocks (X₂ - Z₂) X₂ X₂ (X₂ + Y₂) :
        QIT.CMatrix (Sum α α)).PosSemidef) :
    (Matrix.fromBlocks
        ((t • X₁ + (1 - t) • X₂) - (t • Z₁ + (1 - t) • Z₂))
        (t • X₁ + (1 - t) • X₂)
        (t • X₁ + (1 - t) • X₂)
        ((t • X₁ + (1 - t) • X₂) + (t • Y₁ + (1 - t) • Y₂)) :
      QIT.CMatrix (Sum α α)).PosSemidef := by
  have hconv :=
    Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul h₁ ht0)
      (Matrix.PosSemidef.smul h₂ (sub_nonneg.mpr ht1))
  convert hconv using 1
  ext (_ | _) (_ | _) <;>
    simp [Matrix.fromBlocks_smul, sub_eq_add_neg] <;>
    ring



section AndoResolvent

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]













end AndoResolvent



end

end Matrix

namespace QIT

universe u



end QIT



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

open Matrix

universe u v



variable {α : Type u} {β : Type v}

theorem solution [Fintype α] [DecidableEq α]
    {X₁ X₂ Y₁ Y₂ : QIT.CMatrix α}
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • parallelSum X₁ Y₁ + (1 - t) • parallelSum X₂ Y₂ ≤
      parallelSum
        (t • X₁ + (1 - t) • X₂)
        (t • Y₁ + (1 - t) • Y₂) := by
  have hXY₁ : (X₁ + Y₁).PosDef :=
    Matrix.PosDef.posSemidef_add hX₁ hY₁
  have hXY₂ : (X₂ + Y₂).PosDef :=
    Matrix.PosDef.posSemidef_add hX₂ hY₂
  have hblock₁ :
      (Matrix.fromBlocks (X₁ - parallelSum X₁ Y₁) X₁ X₁ (X₁ + Y₁) :
        QIT.CMatrix (Sum α α)).PosSemidef :=
    (le_parallelSum_iff_fromBlocks_posSemidef hX₁.isHermitian hXY₁).mp (le_refl _)
  have hblock₂ :
      (Matrix.fromBlocks (X₂ - parallelSum X₂ Y₂) X₂ X₂ (X₂ + Y₂) :
        QIT.CMatrix (Sum α α)).PosSemidef :=
    (le_parallelSum_iff_fromBlocks_posSemidef hX₂.isHermitian hXY₂).mp (le_refl _)
  have hXbar :
      (t • X₁ + (1 - t) • X₂).PosSemidef :=
    Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul hX₁ ht0)
      (Matrix.PosSemidef.smul hX₂ (sub_nonneg.mpr ht1))
  have hYbar :
      (t • Y₁ + (1 - t) • Y₂).PosDef :=
    Matrix.PosDef.convexCombination hY₁ hY₂ ht0 ht1
  have hXYbar :
      ((t • X₁ + (1 - t) • X₂) + (t • Y₁ + (1 - t) • Y₂)).PosDef :=
    Matrix.PosDef.posSemidef_add hXbar hYbar
  have hblock :
      (Matrix.fromBlocks
          ((t • X₁ + (1 - t) • X₂) -
            (t • parallelSum X₁ Y₁ + (1 - t) • parallelSum X₂ Y₂))
          (t • X₁ + (1 - t) • X₂)
          (t • X₁ + (1 - t) • X₂)
          ((t • X₁ + (1 - t) • X₂) + (t • Y₁ + (1 - t) • Y₂)) :
        QIT.CMatrix (Sum α α)).PosSemidef :=
    fromBlocks_parallelSum_hypograph_convex_posSemidef
      ht0 ht1 hblock₁ hblock₂
  exact
    (le_parallelSum_iff_fromBlocks_posSemidef hXbar.isHermitian hXYbar).mpr hblock
