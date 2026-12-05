-- Prove2me | Theorems.hex_a5.hex_20.Thm_Matrix_parallelSum_concave_posDef
-- name    : Matrix.parallelSum_concave_posDef
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:00:39.902884+00:00
-- url     : https://prove2.me/theorems/a5203d09-a278-5fae-adf0-c527676ac47a
-- title:
--   Concavity of the parallel sum on PSD/PD pairs, obtained from the
-- statement:
--   Concavity of the parallel sum on PSD/PD pairs, obtained from the
--   Schur-complement hypograph block and PSD closure under convex combinations.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/BlockMatrix.lean#L320-L365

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

theorem Matrix.parallelSum_concave_posDef [Fintype α] [DecidableEq α]
    {X₁ X₂ Y₁ Y₂ : QIT.CMatrix α}
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • parallelSum X₁ Y₁ + (1 - t) • parallelSum X₂ Y₂ ≤
      parallelSum
        (t • X₁ + (1 - t) • X₂)
        (t • Y₁ + (1 - t) • Y₂) := by sorry
