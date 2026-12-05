-- Prove2me | solution 1 for Matrix.andoResolventIntegrand_weighted_concave_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:08:24.383199+00:00
-- url     : https://prove2.me/submissions/51981f5a-88ed-4324-bd94-19f612502f78

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_00.hex_3b.Thm_Matrix_andoResolventIntegrand_concave_posDef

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
    {A₁ A₂ : QIT.CMatrix a} {B₁ B₂ : QIT.CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {r t w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • (w • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
        (1 - t) • (w • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) ≤
      w • andoResolventIntegrand (a := a) (b := b) r
        (t • A₁ + (1 - t) • A₂)
        (t • B₁ + (1 - t) • B₂) := by
  let L : QIT.CMatrix (a × b) :=
    t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
      (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂
  let R : QIT.CMatrix (a × b) :=
    andoResolventIntegrand (a := a) (b := b) r
      (t • A₁ + (1 - t) • A₂)
      (t • B₁ + (1 - t) • B₂)
  have h : L ≤ R :=
    andoResolventIntegrand_concave_posDef hA₁ hA₂ hB₁ hB₂ hr ht0 ht1
  have hdiff : (R - L).PosSemidef := Matrix.le_iff.mp h
  have hscaled : (w • (R - L)).PosSemidef :=
    Matrix.PosSemidef.smul hdiff hw
  have hdiff_eq :
      w • R -
          (t • (w • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
            (1 - t) • (w • andoResolventIntegrand (a := a) (b := b) r A₂ B₂)) =
        w • (R - L) := by
    ext i j
    simp [L, Matrix.sub_apply, Matrix.smul_apply]
    ring
  exact Matrix.le_iff.mpr (by simpa [hdiff_eq, R] using hscaled)
