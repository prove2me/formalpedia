-- Prove2me | Theorems.hex_44.hex_29.Thm_Matrix_andoResolventIntegrand_weighted_concave_posDef
-- name    : Matrix.andoResolventIntegrand_weighted_concave_posDef
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:00:40.655026+00:00
-- url     : https://prove2.me/theorems/4429acf0-c66a-5739-b2ab-b5b1761d9a53
-- title:
--   Nonnegative scalar multiples preserve the pointwise concavity of Ando's
-- statement:
--   Nonnegative scalar multiples preserve the pointwise concavity of Ando's
--   resolvent integrand. This is the exact shape used under the positive
--   Audenaert integral weight.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/BlockMatrix.lean#L561-L594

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

theorem Matrix.andoResolventIntegrand_weighted_concave_posDef
    {A₁ A₂ : QIT.CMatrix a} {B₁ B₂ : QIT.CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {r t w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • (w • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
        (1 - t) • (w • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) ≤
      w • andoResolventIntegrand (a := a) (b := b) r
        (t • A₁ + (1 - t) • A₂)
        (t • B₁ + (1 - t) • B₂) := by sorry
