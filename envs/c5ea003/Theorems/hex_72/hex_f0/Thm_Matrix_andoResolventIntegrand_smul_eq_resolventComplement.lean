-- Prove2me | Theorems.hex_72.hex_f0.Thm_Matrix_andoResolventIntegrand_smul_eq_resolventComplement
-- name    : Matrix.andoResolventIntegrand_smul_eq_resolventComplement
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:00:27.342245+00:00
-- url     : https://prove2.me/theorems/72f0b7c7-bdd9-5bc0-9d52-54f88dcd9e3a
-- title:
--   Resolvent-complement form of the tensorized Ando integrand:
-- statement:
--   Resolvent-complement form of the tensorized Ando integrand:
--   `r * (A ⊗ I) (A ⊗ I + r I ⊗ B)⁻¹ (I ⊗ B)` is the Schur-complement
--   expression `X - X (X + rZ)⁻¹ X` with `X = A ⊗ I` and `Z = I ⊗ B`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/BlockMatrix.lean#L399-L434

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

open Matrix

universe u v



variable {α : Type u} {β : Type v}





























































variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem Matrix.andoResolventIntegrand_smul_eq_resolventComplement
    {r : ℝ} {A : QIT.CMatrix a} {B : QIT.CMatrix b}
    (hA : A.PosSemidef) (hB : B.PosDef) (hr : 0 < r) :
    r • andoResolventIntegrand (a := a) (b := b) r A B =
      Matrix.kronecker A (1 : QIT.CMatrix b) -
        Matrix.kronecker A (1 : QIT.CMatrix b) *
          (Matrix.kronecker A (1 : QIT.CMatrix b) +
            r • Matrix.kronecker (1 : QIT.CMatrix a) B)⁻¹ *
          Matrix.kronecker A (1 : QIT.CMatrix b) := by sorry
