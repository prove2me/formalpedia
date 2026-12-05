-- Prove2me | Theorems.hex_00.hex_3b.Thm_Matrix_andoResolventIntegrand_concave_posDef
-- name    : Matrix.andoResolventIntegrand_concave_posDef
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:00:25.032787+00:00
-- url     : https://prove2.me/theorems/003bdc24-bc28-54c7-9c35-d3e111b77c65
-- title:
--   Pointwise concavity of Ando's resolvent integrand in the positive
-- statement:
--   Pointwise concavity of Ando's resolvent integrand in the positive
--   definite reference argument.
--
--   This is the Schur-complement/parallel-sum step needed before integrating the
--   Audenaert representation in the Lieb--Ando trace concavity route.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/BlockMatrix.lean#L436-L559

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

theorem Matrix.andoResolventIntegrand_concave_posDef
    {A₁ A₂ : QIT.CMatrix a} {B₁ B₂ : QIT.CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
        (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂ ≤
      andoResolventIntegrand (a := a) (b := b) r
        (t • A₁ + (1 - t) • A₂)
        (t • B₁ + (1 - t) • B₂) := by sorry
