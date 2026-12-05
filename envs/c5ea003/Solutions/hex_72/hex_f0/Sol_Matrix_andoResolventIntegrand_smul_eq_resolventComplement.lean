-- Prove2me | solution 1 for Matrix.andoResolventIntegrand_smul_eq_resolventComplement
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:10.01924+00:00
-- url     : https://prove2.me/submissions/9e6acca9-9c2d-46c4-a995-45866aa79a22

import Definitions.hex_50.hex_f3.Def_QIT_Util_BlockMatrix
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



























































section AndoResolvent

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



/-- The Ando resolvent denominator is positive definite when `A ≥ 0`, `B > 0`,
and `r > 0`. -/
theorem andoDenom_posDef
    {r : ℝ} {A : QIT.CMatrix a} {B : QIT.CMatrix b}
    (hA : A.PosSemidef) (hB : B.PosDef) (hr : 0 < r) :
    (Matrix.kronecker A (1 : QIT.CMatrix b) +
      r • Matrix.kronecker (1 : QIT.CMatrix a) B).PosDef := by
  have hleft :
      (Matrix.kronecker A (1 : QIT.CMatrix b)).PosSemidef :=
    hA.kronecker Matrix.PosSemidef.one
  have hright₀ :
      (Matrix.kronecker (1 : QIT.CMatrix a) B).PosDef :=
    Matrix.PosDef.one.kronecker hB
  have hright :
      (r • Matrix.kronecker (1 : QIT.CMatrix a) B).PosDef :=
    Matrix.PosDef.smul hright₀ hr
  exact Matrix.PosDef.posSemidef_add hleft hright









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





























































variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem solution
    {r : ℝ} {A : QIT.CMatrix a} {B : QIT.CMatrix b}
    (hA : A.PosSemidef) (hB : B.PosDef) (hr : 0 < r) :
    r • andoResolventIntegrand (a := a) (b := b) r A B =
      Matrix.kronecker A (1 : QIT.CMatrix b) -
        Matrix.kronecker A (1 : QIT.CMatrix b) *
          (Matrix.kronecker A (1 : QIT.CMatrix b) +
            r • Matrix.kronecker (1 : QIT.CMatrix a) B)⁻¹ *
          Matrix.kronecker A (1 : QIT.CMatrix b) := by
  let X : QIT.CMatrix (a × b) := Matrix.kronecker A (1 : QIT.CMatrix b)
  let Z : QIT.CMatrix (a × b) := Matrix.kronecker (1 : QIT.CMatrix a) B
  let D : QIT.CMatrix (a × b) := X + r • Z
  have hD : D.PosDef := by
    simpa [X, Z, D] using andoDenom_posDef (a := a) (b := b) hA hB hr
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hright : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hdet
  have hXD : X * D⁻¹ * D = X := by
    rw [Matrix.mul_assoc, hright, Matrix.mul_one]
  calc
    r • andoResolventIntegrand (a := a) (b := b) r A B
        = X * D⁻¹ * (r • Z) := by
          simp [andoResolventIntegrand, X, Z, D, Matrix.mul_assoc]
    _ = X * D⁻¹ * (D - X) := by
          congr 2
          simp [D, sub_eq_add_neg, add_assoc, add_comm]
    _ = X - X * D⁻¹ * X := by
          rw [mul_sub, hXD]
    _ = Matrix.kronecker A (1 : QIT.CMatrix b) -
        Matrix.kronecker A (1 : QIT.CMatrix b) *
          (Matrix.kronecker A (1 : QIT.CMatrix b) +
            r • Matrix.kronecker (1 : QIT.CMatrix a) B)⁻¹ *
          Matrix.kronecker A (1 : QIT.CMatrix b) := by
          simp [X, Z, D]
