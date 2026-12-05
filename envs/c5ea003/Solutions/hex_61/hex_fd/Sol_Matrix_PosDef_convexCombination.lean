-- Prove2me | solution 1 for Matrix.PosDef.convexCombination
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:04.256298+00:00
-- url     : https://prove2.me/submissions/f76d81e1-816c-499e-9179-5f3c008143d9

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

theorem solution [Fintype α] {A B : QIT.CMatrix α}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t • A + (1 - t) • B).PosDef := by
  by_cases ht_zero : t = 0
  · subst t
    simpa using hB
  by_cases ht_one : t = 1
  · subst t
    simpa using hA
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
  have h1tpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
  exact Matrix.PosDef.add
    (Matrix.PosDef.smul hA htpos)
    (Matrix.PosDef.smul hB h1tpos)
