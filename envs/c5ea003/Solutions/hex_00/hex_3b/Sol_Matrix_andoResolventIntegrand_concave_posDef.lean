-- Prove2me | solution 1 for Matrix.andoResolventIntegrand_concave_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:07:50.321767+00:00
-- url     : https://prove2.me/submissions/6ee00352-6421-4dc6-a5cb-e25e7d9c36db

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_61.hex_fd.Thm_Matrix_PosDef_convexCombination
import Theorems.hex_72.hex_f0.Thm_Matrix_andoResolventIntegrand_smul_eq_resolventComplement
import Theorems.hex_a5.hex_20.Thm_Matrix_parallelSum_concave_posDef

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
    {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
        (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂ ≤
      andoResolventIntegrand (a := a) (b := b) r
        (t • A₁ + (1 - t) • A₂)
        (t • B₁ + (1 - t) • B₂) := by
  let X₁ : QIT.CMatrix (a × b) := Matrix.kronecker A₁ (1 : QIT.CMatrix b)
  let X₂ : QIT.CMatrix (a × b) := Matrix.kronecker A₂ (1 : QIT.CMatrix b)
  let Z₁ : QIT.CMatrix (a × b) := Matrix.kronecker (1 : QIT.CMatrix a) B₁
  let Z₂ : QIT.CMatrix (a × b) := Matrix.kronecker (1 : QIT.CMatrix a) B₂
  have hX₁ : X₁.PosSemidef := by
    simpa [X₁] using hA₁.kronecker Matrix.PosSemidef.one
  have hX₂ : X₂.PosSemidef := by
    simpa [X₂] using hA₂.kronecker Matrix.PosSemidef.one
  have hY₁ : (r • Z₁).PosDef := by
    have hZ₁ : Z₁.PosDef := by
      simpa [Z₁] using Matrix.PosDef.one.kronecker hB₁
    exact Matrix.PosDef.smul hZ₁ hr
  have hY₂ : (r • Z₂).PosDef := by
    have hZ₂ : Z₂.PosDef := by
      simpa [Z₂] using Matrix.PosDef.one.kronecker hB₂
    exact Matrix.PosDef.smul hZ₂ hr
  have hYbar :
      r • (t • Z₁ + (1 - t) • Z₂) =
        t • (r • Z₁) + (1 - t) • (r • Z₂) := by
    ext i j
    simp [Matrix.smul_apply]
    ring
  have hps :
      t • Matrix.parallelSum X₁ (r • Z₁) +
          (1 - t) • Matrix.parallelSum X₂ (r • Z₂) ≤
        Matrix.parallelSum
          (t • X₁ + (1 - t) • X₂)
          (t • (r • Z₁) + (1 - t) • (r • Z₂)) :=
    Matrix.parallelSum_concave_posDef hX₁ hX₂ hY₁ hY₂ ht0 ht1
  have hscale :
      r • (t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
          (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) ≤
        r • andoResolventIntegrand (a := a) (b := b) r
          (t • A₁ + (1 - t) • A₂)
          (t • B₁ + (1 - t) • B₂) := by
    have hAbar : (t • A₁ + (1 - t) • A₂).PosSemidef :=
      Matrix.PosSemidef.add
        (Matrix.PosSemidef.smul hA₁ ht0)
        (Matrix.PosSemidef.smul hA₂ (sub_nonneg.mpr ht1))
    have hBbar : (t • B₁ + (1 - t) • B₂).PosDef :=
      Matrix.PosDef.convexCombination hB₁ hB₂ ht0 ht1
    have hXbar :
        Matrix.kronecker (t • A₁ + (1 - t) • A₂) (1 : QIT.CMatrix b) =
          t • X₁ + (1 - t) • X₂ := by
      ext i j
      simp [X₁, X₂, Matrix.kronecker, Matrix.kroneckerMap_apply, add_mul,
        mul_comm, mul_left_comm, mul_assoc]
    have hZbar :
        Matrix.kronecker (1 : QIT.CMatrix a) (t • B₁ + (1 - t) • B₂) =
          t • Z₁ + (1 - t) • Z₂ := by
      ext i j
      simp [Z₁, Z₂, Matrix.kronecker, Matrix.kroneckerMap_apply, add_mul,
        mul_comm, mul_left_comm, mul_assoc]
    have hleft₁ :
        r • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ =
          Matrix.parallelSum X₁ (r • Z₁) := by
      rw [andoResolventIntegrand_smul_eq_resolventComplement hA₁ hB₁ hr]
      simp [Matrix.parallelSum, X₁, Z₁]
    have hleft₂ :
        r • andoResolventIntegrand (a := a) (b := b) r A₂ B₂ =
          Matrix.parallelSum X₂ (r • Z₂) := by
      rw [andoResolventIntegrand_smul_eq_resolventComplement hA₂ hB₂ hr]
      simp [Matrix.parallelSum, X₂, Z₂]
    have hright :
        r • andoResolventIntegrand (a := a) (b := b) r
            (t • A₁ + (1 - t) • A₂)
            (t • B₁ + (1 - t) • B₂) =
          Matrix.parallelSum
            (t • X₁ + (1 - t) • X₂)
            (t • (r • Z₁) + (1 - t) • (r • Z₂)) := by
      rw [andoResolventIntegrand_smul_eq_resolventComplement hAbar hBbar hr]
      rw [hXbar, hZbar, hYbar]
      rfl
    have hleft_scaled :
        r • (t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
            (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) =
          t • Matrix.parallelSum X₁ (r • Z₁) +
            (1 - t) • Matrix.parallelSum X₂ (r • Z₂) := by
      rw [smul_add]
      calc
        r • (t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
            r • ((1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) =
          t • (r • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
            (1 - t) • (r • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) := by
            ext i j
            simp [Matrix.smul_apply]
            ring
        _ = t • Matrix.parallelSum X₁ (r • Z₁) +
            (1 - t) • Matrix.parallelSum X₂ (r • Z₂) := by
            rw [hleft₁, hleft₂]
    rw [hleft_scaled, hright]
    exact hps
  let L : QIT.CMatrix (a × b) :=
    t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
      (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂
  let R : QIT.CMatrix (a × b) :=
    andoResolventIntegrand (a := a) (b := b) r
      (t • A₁ + (1 - t) • A₂)
      (t • B₁ + (1 - t) • B₂)
  have hdiff : (r • R - r • L).PosSemidef := by
    exact Matrix.le_iff.mp (by simpa [L, R] using hscale)
  have hdiff_scaled : ((r⁻¹ : ℝ) • (r • R - r • L)).PosSemidef :=
    Matrix.PosSemidef.smul hdiff (inv_nonneg.mpr hr.le)
  have hdiff_eq : (r⁻¹ : ℝ) • (r • R - r • L) = R - L := by
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply]
    field_simp [hr.ne']
  rw [hdiff_eq] at hdiff_scaled
  exact Matrix.le_iff.mpr (by simpa [L, R] using hdiff_scaled)
