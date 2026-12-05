-- Prove2me | Theorems.hex_61.hex_fd.Thm_Matrix_PosDef_convexCombination
-- name    : Matrix.PosDef.convexCombination
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:00:16.287887+00:00
-- url     : https://prove2.me/theorems/61fdc5ff-5e98-584e-802e-9d165f7c064b
-- title:
--   Positive definite matrices are closed under binary convex combinations
-- statement:
--   Positive definite matrices are closed under binary convex combinations.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/BlockMatrix.lean#L278-L292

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

theorem Matrix.PosDef.convexCombination [Fintype α] {A B : QIT.CMatrix α}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t • A + (1 - t) • B).PosDef := by sorry
