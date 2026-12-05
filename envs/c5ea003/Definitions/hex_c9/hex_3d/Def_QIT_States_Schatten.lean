-- Prove2me | Definitions.hex_c9.hex_3d.Def_QIT_States_Schatten
-- name    : QIT_States_Schatten
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:50.306696+00:00
-- url     : https://prove2.me/theorems/c93d3b94-37f1-5aa4-be28-7c31b74776d7
-- title:
--   Finite-dimensional Schatten `p`-norm kernels
-- statement:
--   This module introduces the PSD matrix power-trace expression, the associated
--   spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
--   Holder upper bounds used by the one-shot Renyi proof route.
--
--   The reverse-Holder and support-domination side of the route is handled by
--   separate negative-power infrastructure.
--
--   Support domination for finite matrices, represented as kernel inclusion: `M` is supported by `N` when every vector killed by `N` is also killed by `M`.  For PSD matrices this is the finite-dimensional `M << N` condition used in the reverse-Holder variational formula. Support domination is transitive. If multiplying on the right by `N` fixes `M`, then the right kernel of `N` is contained in the right kernel of `M`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean

import Definitions.hex_e9.hex_07.Def_QIT_States_TraceNorm_Distance
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

omit [DecidableEq a] in
theorem partialTraceB_leftKroneckerOne_mul
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : CMatrix a) :
    partialTraceB (a := a) (b := b) (Matrix.kronecker U (1 : CMatrix b) * X) =
      U * partialTraceB (a := a) (b := b) X := by
  ext i i'
  simp [partialTraceB, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq a] in
theorem partialTraceB_mul_leftKroneckerOne
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : CMatrix a) :
    partialTraceB (a := a) (b := b) (X * Matrix.kronecker U (1 : CMatrix b)) =
      partialTraceB (a := a) (b := b) X * U := by
  ext i i'
  simp [partialTraceB, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem partialTraceB_left_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : Matrix.unitaryGroup a ℂ) :
    partialTraceB (a := a) (b := b)
        (star (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) * X *
          Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) =
      star (U : CMatrix a) * partialTraceB (a := a) (b := b) X *
        (U : CMatrix a) := by
  have hstar :
      star (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) =
        Matrix.kronecker (star (U : CMatrix a)) (1 : CMatrix b) := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.conjTranspose_kronecker (U : CMatrix a) (1 : CMatrix b)
  rw [hstar]
  calc
    partialTraceB (a := a) (b := b)
        ((Matrix.kronecker (star (U : CMatrix a)) (1 : CMatrix b) * X) *
          Matrix.kronecker (U : CMatrix a) (1 : CMatrix b))
        =
          partialTraceB (a := a) (b := b)
            (Matrix.kronecker (star (U : CMatrix a)) (1 : CMatrix b) * X) *
            (U : CMatrix a) := by
            rw [partialTraceB_mul_leftKroneckerOne]
    _ = (star (U : CMatrix a) * partialTraceB (a := a) (b := b) X) *
          (U : CMatrix a) := by
            rw [partialTraceB_leftKroneckerOne_mul]
    _ = star (U : CMatrix a) * partialTraceB (a := a) (b := b) X *
          (U : CMatrix a) := by
            rw [Matrix.mul_assoc]

theorem partialTraceB_right_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (V : Matrix.unitaryGroup b ℂ) :
    partialTraceB (a := a) (b := b)
        (star (Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) * X *
          Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) =
      partialTraceB (a := a) (b := b) X := by
  classical
  ext i i'
  have hstar :
      star (Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) =
        Matrix.kronecker (1 : CMatrix a) (star (V : CMatrix b)) := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.conjTranspose_kronecker (1 : CMatrix a) (V : CMatrix b)
  rw [hstar]
  simp [partialTraceB, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm, mul_comm]
  have hunit : (V : CMatrix b) * star (V : CMatrix b) = 1 :=
    Unitary.coe_mul_star_self V
  have hrow : ∀ x₁ x₂ : b,
      (∑ x, (V : CMatrix b) x₁ x * star ((V : CMatrix b) x₂ x)) =
        if x₁ = x₂ then 1 else 0 := by
    intro x₁ x₂
    have h := congrFun (congrFun hunit x₁) x₂
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h
  calc
    ∑ x, ∑ x_1, ∑ x_2,
        X (i, x_2) (i', x_1) *
          ((V : CMatrix b) x_1 x * star ((V : CMatrix b) x_2 x))
        =
      ∑ x_1, ∑ x_2, ∑ x,
        X (i, x_2) (i', x_1) *
          ((V : CMatrix b) x_1 x * star ((V : CMatrix b) x_2 x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_1 _ => ?_
        rw [Finset.sum_comm]
    _ =
      ∑ x_1, ∑ x_2,
        X (i, x_2) (i', x_1) *
          (∑ x, (V : CMatrix b) x_1 x * star ((V : CMatrix b) x_2 x)) := by
        simp [Finset.mul_sum]
    _ = ∑ x_1, ∑ x_2,
        X (i, x_2) (i', x_1) * (if x_1 = x_2 then 1 else 0) := by
        simp_rw [hrow]
    _ = ∑ j, X (i, j) (i', j) := by
        simp

theorem partialTraceA_rightKroneckerOne_mul
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (V : CMatrix b) :
    partialTraceA (a := a) (b := b) (Matrix.kronecker (1 : CMatrix a) V * X) =
      V * partialTraceA (a := a) (b := b) X := by
  ext j j'
  simp [partialTraceA, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem partialTraceA_mul_rightKroneckerOne
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (V : CMatrix b) :
    partialTraceA (a := a) (b := b) (X * Matrix.kronecker (1 : CMatrix a) V) =
      partialTraceA (a := a) (b := b) X * V := by
  ext j j'
  simp [partialTraceA, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem partialTraceA_right_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (V : Matrix.unitaryGroup b ℂ) :
    partialTraceA (a := a) (b := b)
        (star (Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) * X *
          Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) =
      star (V : CMatrix b) * partialTraceA (a := a) (b := b) X *
        (V : CMatrix b) := by
  have hstar :
      star (Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) =
        Matrix.kronecker (1 : CMatrix a) (star (V : CMatrix b)) := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.conjTranspose_kronecker (1 : CMatrix a) (V : CMatrix b)
  rw [hstar]
  calc
    partialTraceA (a := a) (b := b)
        ((Matrix.kronecker (1 : CMatrix a) (star (V : CMatrix b)) * X) *
          Matrix.kronecker (1 : CMatrix a) (V : CMatrix b))
        =
          partialTraceA (a := a) (b := b)
            (Matrix.kronecker (1 : CMatrix a) (star (V : CMatrix b)) * X) *
            (V : CMatrix b) := by
            rw [partialTraceA_mul_rightKroneckerOne]
    _ = (star (V : CMatrix b) * partialTraceA (a := a) (b := b) X) *
          (V : CMatrix b) := by
            rw [partialTraceA_rightKroneckerOne_mul]
    _ = star (V : CMatrix b) * partialTraceA (a := a) (b := b) X *
          (V : CMatrix b) := by
            rw [Matrix.mul_assoc]

theorem partialTraceA_left_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : Matrix.unitaryGroup a ℂ) :
    partialTraceA (a := a) (b := b)
        (star (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) * X *
          Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) =
      partialTraceA (a := a) (b := b) X := by
  classical
  ext j j'
  have hstar :
      star (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) =
        Matrix.kronecker (star (U : CMatrix a)) (1 : CMatrix b) := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.conjTranspose_kronecker (U : CMatrix a) (1 : CMatrix b)
  rw [hstar]
  simp [partialTraceA, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm, mul_comm]
  have hunit : (U : CMatrix a) * star (U : CMatrix a) = 1 :=
    Unitary.coe_mul_star_self U
  have hrow : ∀ x₁ x₂ : a,
      (∑ x, (U : CMatrix a) x₁ x * star ((U : CMatrix a) x₂ x)) =
        if x₁ = x₂ then 1 else 0 := by
    intro x₁ x₂
    have h := congrFun (congrFun hunit x₁) x₂
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h
  calc
    ∑ x, ∑ x_1, ∑ x_2,
        X (x_2, j) (x_1, j') *
          ((U : CMatrix a) x_1 x * star ((U : CMatrix a) x_2 x))
        =
      ∑ x_1, ∑ x_2, ∑ x,
        X (x_2, j) (x_1, j') *
          ((U : CMatrix a) x_1 x * star ((U : CMatrix a) x_2 x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_1 _ => ?_
        rw [Finset.sum_comm]
    _ =
      ∑ x_1, ∑ x_2,
        X (x_2, j) (x_1, j') *
          (∑ x, (U : CMatrix a) x_1 x * star ((U : CMatrix a) x_2 x)) := by
        simp [Finset.mul_sum]
    _ = ∑ x_1, ∑ x_2,
        X (x_2, j) (x_1, j') * (if x_1 = x_2 then 1 else 0) := by
        simp_rw [hrow]
    _ = ∑ i, X (i, j) (i, j') := by
        simp

theorem partialTraceB_local_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : Matrix.unitaryGroup a ℂ)
    (V : Matrix.unitaryGroup b ℂ) :
    partialTraceB (a := a) (b := b)
        (star (Matrix.kronecker (U : CMatrix a) (V : CMatrix b)) * X *
          Matrix.kronecker (U : CMatrix a) (V : CMatrix b)) =
      star (U : CMatrix a) * partialTraceB (a := a) (b := b) X *
        (U : CMatrix a) := by
  let K : CMatrix (Prod a b) := Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)
  let L : CMatrix (Prod a b) := Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)
  have hfactor :
      Matrix.kronecker (U : CMatrix a) (V : CMatrix b) = K * L := by
    simpa using
      (Matrix.mul_kronecker_mul (U : CMatrix a) (1 : CMatrix a)
        (1 : CMatrix b) (V : CMatrix b))
  rw [hfactor]
  have houter :
      partialTraceB (a := a) (b := b) (star (K * L) * X * (K * L)) =
        partialTraceB (a := a) (b := b) (star K * X * K) := by
    rw [star_mul]
    simpa [K, L, Matrix.mul_assoc] using
      partialTraceB_right_unitary_conj (a := a) (b := b) (star K * X * K) V
  rw [houter]
  simpa [K] using partialTraceB_left_unitary_conj (a := a) (b := b) X U

theorem partialTraceA_local_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : Matrix.unitaryGroup a ℂ)
    (V : Matrix.unitaryGroup b ℂ) :
    partialTraceA (a := a) (b := b)
        (star (Matrix.kronecker (U : CMatrix a) (V : CMatrix b)) * X *
          Matrix.kronecker (U : CMatrix a) (V : CMatrix b)) =
      star (V : CMatrix b) * partialTraceA (a := a) (b := b) X *
        (V : CMatrix b) := by
  let K : CMatrix (Prod a b) := Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)
  let L : CMatrix (Prod a b) := Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)
  have hfactor :
      Matrix.kronecker (U : CMatrix a) (V : CMatrix b) = K * L := by
    simpa using
      (Matrix.mul_kronecker_mul (U : CMatrix a) (1 : CMatrix a)
        (1 : CMatrix b) (V : CMatrix b))
  rw [hfactor]
  have houter :
      partialTraceA (a := a) (b := b) (star (K * L) * X * (K * L)) =
        star (V : CMatrix b) *
          partialTraceA (a := a) (b := b) (star K * X * K) *
            (V : CMatrix b) := by
    rw [star_mul]
    simpa [K, L, Matrix.mul_assoc] using
      partialTraceA_right_unitary_conj (a := a) (b := b) (star K * X * K) V
  rw [houter]
  rw [partialTraceA_left_unitary_conj (a := a) (b := b) X U]

theorem kronecker_mem_unitaryGroup
    {b : Type v} [Fintype b] [DecidableEq b]
    (U : Matrix.unitaryGroup a ℂ) (V : Matrix.unitaryGroup b ℂ) :
    Matrix.kronecker (U : CMatrix a) (V : CMatrix b) ∈
      Matrix.unitaryGroup (Prod a b) ℂ := by
  exact kronecker_mem_unitary U.2 V.2

namespace Matrix

/-- Support domination for finite matrices, represented as kernel inclusion:
`M` is supported by `N` when every vector killed by `N` is also killed by
`M`.  For PSD matrices this is the finite-dimensional `M << N` condition
used in the reverse-Holder variational formula. -/
def Supports (M N : CMatrix a) : Prop :=
  ∀ v : a → ℂ, N.mulVec v = 0 → M.mulVec v = 0

omit [DecidableEq a] in
theorem Supports.refl (M : CMatrix a) : Supports M M :=
  fun _ h => h



omit [DecidableEq a] in
/-- Support domination is transitive. -/
theorem Supports.trans {M N P : CMatrix a}
    (hMN : Supports M N) (hNP : Supports N P) :
    Supports M P := by
  intro v hv
  exact hMN v (hNP v hv)







omit [DecidableEq a] in
/-- If multiplying on the right by `N` fixes `M`, then the right kernel of
`N` is contained in the right kernel of `M`. -/
theorem Supports.of_mul_right_eq_self {M N : CMatrix a}
    (h : M * N = M) :
    Supports M N := by
  intro v hv
  have hmul := congrArg (fun A : CMatrix a => Matrix.mulVec A v) h.symm
  calc
    Matrix.mulVec M v = Matrix.mulVec (M * N) v := by
      simpa using hmul
    _ = Matrix.mulVec M (Matrix.mulVec N v) := by
      rw [Matrix.mulVec_mulVec]
    _ = 0 := by
      simp [hv]







/-- Entrywise support domination for real diagonal matrices. -/
theorem Supports.diagonal_of_real_zero_imp_zero {d e : a → ℝ}
    (h : ∀ i, e i = 0 → d i = 0) :
    Supports
      (Matrix.diagonal fun i => ((d i : ℝ) : ℂ) : CMatrix a)
      (Matrix.diagonal fun i => ((e i : ℝ) : ℂ) : CMatrix a) := by
  intro v hv
  ext i
  have hi := congrFun hv i
  by_cases he : e i = 0
  · simp [Matrix.mulVec, dotProduct, Matrix.diagonal, h i he]
  · have heC : ((e i : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast he
    have hvi : v i = 0 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal, heC] using hi
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal, hvi]

variable {r : Type v} [Fintype r] [DecidableEq r]







/-- Rectangular isometry conjugation as a non-unital star algebra homomorphism.

This is the right algebraic object for non-unital continuous functional
calculus: `X ↦ V X Vᴴ` preserves products and stars whenever `Vᴴ V = I`, but
it does not preserve the unit unless `V` is square unitary. -/
noncomputable def isometryConjNonUnitalStarAlgHom
    (V : Matrix r a ℂ) (hV : Matrix.conjTranspose V * V = (1 : CMatrix a)) :
    CMatrix a →⋆ₙₐ[ℂ] CMatrix r where
  toFun A := V * A * Matrix.conjTranspose V
  map_zero' := by simp
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by
    calc
      V * (A * B) * Matrix.conjTranspose V =
          V * A * (Matrix.conjTranspose V * V) * B * Matrix.conjTranspose V := by
            rw [hV]
            simp [Matrix.mul_assoc]
      _ = (V * A * Matrix.conjTranspose V) *
            (V * B * Matrix.conjTranspose V) := by
            simp [Matrix.mul_assoc]
  map_smul' c A := by
    ext i j
    simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  map_star' A := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Support domination is invariant under simultaneous unitary conjugation. -/
theorem Supports.unitary_conj {M N : CMatrix a} (h : Supports M N)
    (U : Matrix.unitaryGroup a ℂ) :
    Supports
      ((U : CMatrix a) * M * star (U : CMatrix a))
      ((U : CMatrix a) * N * star (U : CMatrix a)) := by
  intro v hv
  have hleft := congrArg (fun w => star (U : CMatrix a) *ᵥ w) hv
  have hN : N *ᵥ (star (U : CMatrix a) *ᵥ v) = 0 := by
    have hUU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
      Unitary.coe_star_mul_self U
    have hmat : star (U : CMatrix a) * ((U : CMatrix a) * N * star (U : CMatrix a)) =
        N * star (U : CMatrix a) := by
      calc
        star (U : CMatrix a) * ((U : CMatrix a) * N * star (U : CMatrix a))
            = (star (U : CMatrix a) * ((U : CMatrix a) * N)) *
                star (U : CMatrix a) := by noncomm_ring
        _ = ((star (U : CMatrix a) * (U : CMatrix a)) * N) *
                star (U : CMatrix a) := by rw [← Matrix.mul_assoc]
        _ = N * star (U : CMatrix a) := by rw [hUU, Matrix.one_mul]
    simpa [Matrix.mulVec_mulVec, hmat] using hleft
  have hM : M *ᵥ (star (U : CMatrix a) *ᵥ v) = 0 :=
    h (star (U : CMatrix a) *ᵥ v) hN
  have hright := congrArg (fun w => (U : CMatrix a) *ᵥ w) hM
  have hUU : (U : CMatrix a) * star (U : CMatrix a) = 1 :=
    Unitary.coe_mul_star_self U
  have hmat : (U : CMatrix a) * (M * star (U : CMatrix a)) =
      (U : CMatrix a) * M * star (U : CMatrix a) := by
    rw [Matrix.mul_assoc]
  simpa [Matrix.mulVec_mulVec, hmat, hUU] using hright

end Matrix

/-- Each row of a finite unitary matrix has squared entry norms summing to one. -/
theorem unitary_row_normSq_sum (U : Matrix.unitaryGroup a ℂ) (i : a) :
    ∑ j, Complex.normSq ((U : CMatrix a) i j) = 1 := by
  have hunit : (U : CMatrix a) * star (U : CMatrix a) = 1 := by
    exact Unitary.coe_mul_star_self U
  have hij := congrFun (congrFun hunit i) i
  have hre := congrArg Complex.re hij
  simpa [Matrix.mul_apply, Matrix.one_apply, Complex.normSq_eq_conj_mul_self,
    mul_comm] using hre

/-- Each column of a finite unitary matrix has squared entry norms summing to one. -/
theorem unitary_col_normSq_sum (U : Matrix.unitaryGroup a ℂ) (j : a) :
    ∑ i, Complex.normSq ((U : CMatrix a) i j) = 1 := by
  have hunit : star (U : CMatrix a) * (U : CMatrix a) = 1 := by
    exact Unitary.coe_star_mul_self U
  have hij := congrFun (congrFun hunit j) j
  have hre := congrArg Complex.re hij
  simpa [Matrix.mul_apply, Matrix.one_apply, Complex.normSq_eq_conj_mul_self,
    mul_comm] using hre

/-- A PSD matrix diagonal entry is the convex spectral average determined by
the corresponding eigenvector-unitary row. -/
theorem posSemidef_diagonal_re_eq_eigenvalue_weighted_sum
    {B : CMatrix a} (hB : B.PosSemidef) (i : a) :
    (B i i).re =
      ∑ j, hB.isHermitian.eigenvalues j *
        Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hB.isHermitian.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal
    (fun j => ((hB.isHermitian.eigenvalues j : ℝ) : ℂ))
  have hBdiag : B = (U : CMatrix a) * D * (U⁻¹ : Matrix.unitaryGroup a ℂ) := by
    simpa [U, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hB.isHermitian.spectral_theorem
  have hentry := congrFun (congrFun hBdiag i) i
  have hre := congrArg Complex.re hentry
  simpa [U, D, Matrix.mul_apply, Matrix.diagonal, Complex.normSq_eq_conj_mul_self,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hre

/-- Diagonal entries of a PSD matrix are nonnegative in real part. -/
theorem posSemidef_diagonal_re_nonneg {B : CMatrix a} (hB : B.PosSemidef) (i : a) :
    0 ≤ (B i i).re := by
  rw [posSemidef_diagonal_re_eq_eigenvalue_weighted_sum hB i]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (hB.eigenvalues_nonneg j) (Complex.normSq_nonneg _)

/-- A PSD matrix with a zero diagonal entry has the corresponding row and
column equal to zero. This is the finite-dimensional kernel fact used when a
supported input is moved into the spectral basis of a singular reference. -/
theorem posSemidef_zero_diag_zero_row_col
    {A : CMatrix a} (hA : A.PosSemidef) {i : a} (hii : A i i = 0) (j : a) :
    A i j = 0 ∧ A j i = 0 := by
  classical
  set e : a → ℂ := Pi.single i 1 with he
  have hei : e i = (1 : ℂ) := by
    rw [he, Pi.single_apply, if_pos rfl]
  have hek : ∀ k, k ≠ i → e k = 0 := fun k hk => by
    rw [he, Pi.single_apply, if_neg hk]
  have hmulVec : Matrix.mulVec A e = fun k => A k i := by
    ext k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hei]
    · intro m _ hm
      simp [hek m hm]
    · simp [hei]
  have hform : dotProduct (star e) (Matrix.mulVec A e) = A i i := by
    rw [hmulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hei]
    · intro k _ hk
      simp [hek k hk]
    · simp [hei]
  have hcol : Matrix.mulVec A e = 0 :=
    (hA.dotProduct_mulVec_zero_iff e).mp (by rw [hform, hii])
  have hji : A j i = 0 := by
    have h1 : (fun k => A k i) j = 0 := by
      rw [← hmulVec, hcol]
      simp
    exact h1
  refine ⟨?_, hji⟩
  have hherm : star A = A := hA.isHermitian.eq
  have hij : A i j = star (A j i) := by
    rw [show A i j = star A i j from by rw [hherm], Matrix.star_apply A i j]
  rw [hij, hji, star_zero]

/-- Real zero diagonal form of `posSemidef_zero_diag_zero_row_col`. -/
theorem posSemidef_zero_diag_re_zero_row_col
    {A : CMatrix a} (hA : A.PosSemidef) {i : a}
    (hii : (A i i).re = 0) (j : a) :
    A i j = 0 ∧ A j i = 0 := by
  have hdiag_nonneg : 0 ≤ A i i := Matrix.PosSemidef.diag_nonneg hA (i := i)
  have hdiag_im : (A i i).im = 0 := (Complex.nonneg_iff.mp hdiag_nonneg).2.symm
  have hdiag : A i i = 0 := by
    apply Complex.ext
    · simpa using hii
    · simpa using hdiag_im
  exact posSemidef_zero_diag_zero_row_col hA hdiag j







/-- Real powers of positive semidefinite matrices are positive semidefinite. -/
theorem cMatrix_rpow_posSemidef {s : ℝ} {A : CMatrix a}
    (_hA : A.PosSemidef) :
    (CFC.rpow A s).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := s))



























/-- Finite-dimensional complex powers of a positive-definite matrix, expressed
in its spectral basis.

This is the matrix-valued analytic family needed for Riesz-Thorin style
interpolation. The real-axis compatibility theorem below connects it back to
the repository's existing `CFC.rpow` API. -/
def cMatrixPosDefComplexPower
    (A : CMatrix a) (hA : A.PosDef) (z : ℂ) : CMatrix a :=
  (hA.posSemidef.isHermitian.eigenvectorUnitary : CMatrix a) *
    Matrix.diagonal
      (fun i =>
        Complex.exp (z * ((Real.log (hA.posSemidef.isHermitian.eigenvalues i) : ℝ) : ℂ))) *
      star (hA.posSemidef.isHermitian.eigenvectorUnitary : CMatrix a)


















/-- A positive semidefinite matrix with a zero diagonal entry has zero row and
column at that index. -/
theorem PosSemidef.zero_diag_zero_row_col
    {A : CMatrix a} (hA : A.PosSemidef) {i : a} (hii : A i i = 0) (j : a) :
    A i j = 0 ∧ A j i = 0 := by
  classical
  set e : a → ℂ := Pi.single i 1 with he
  have hei : e i = (1 : ℂ) := by
    rw [he, Pi.single_apply, if_pos rfl]
  have hek : ∀ k, k ≠ i → e k = 0 := fun k hk => by
    rw [he, Pi.single_apply, if_neg hk]
  have hmulVec : Matrix.mulVec A e = fun k => A k i := by
    ext k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hei]
    · intro m _ hm
      simp [hek m hm]
    · simp [hei]
  have hform : dotProduct (star e) (Matrix.mulVec A e) = A i i := by
    rw [hmulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hei]
    · intro k _ hk
      simp [hek k hk]
    · simp [hei]
  have hcol : Matrix.mulVec A e = 0 :=
    (hA.dotProduct_mulVec_zero_iff e).mp (by rw [hform, hii])
  have hji : A j i = 0 := by
    have h1 : (fun k => A k i) j = 0 := by
      rw [← hmulVec, hcol]
      simp
    exact h1
  refine ⟨?_, hji⟩
  have hherm : star A = A := hA.isHermitian.eq
  have hij : A i j = star (A j i) := by
    rw [show A i j = star A i j from by rw [hherm], Matrix.star_apply A i j]
  rw [hij, hji, star_zero]

omit [Fintype a] [DecidableEq a] in
/-- For a positive semidefinite matrix, a diagonal entry with zero real part is
zero as a complex number. -/
theorem PosSemidef.diag_eq_zero_of_re_eq_zero
    {A : CMatrix a} (hA : A.PosSemidef) {i : a} (hii : (A i i).re = 0) :
    A i i = 0 := by
  have hself : star (A i i) = A i i := by
    have h := congrFun (congrFun hA.isHermitian.eq i) i
    simpa [Matrix.star_apply] using h
  apply Complex.ext
  · simpa using hii
  · have him : -(A i i).im = (A i i).im := by
      simpa using congrArg Complex.im hself
    have him_zero : (A i i).im = 0 := by
      nlinarith [him]
    simpa using him_zero

/-- A PSD matrix whose diagonal entries vanish wherever a nonnegative diagonal
support vanishes is supported by that diagonal matrix. -/
theorem Matrix.Supports.of_posSemidef_diagonal
    {M : CMatrix a} (hM : M.PosSemidef) {d : a → ℝ} (_hd : ∀ i, 0 ≤ d i)
    (hzero : ∀ i, d i = 0 → M i i = 0) :
    Matrix.Supports M
      (Matrix.diagonal fun i => ((d i : ℝ) : ℂ) : CMatrix a) := by
  intro v hv
  ext k
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _hj
  by_cases hdj : d j = 0
  · have hcol : M k j = 0 :=
      (PosSemidef.zero_diag_zero_row_col hM (hzero j hdj) k).2
    simp [hcol]
  · have hdjC : ((d j : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hdj
    have hvj : v j = 0 := by
      have hjv := congrFun hv j
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal, hdjC] using hjv
    simp [hvj]

namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]

/-- A bipartite density matrix is supported on the tensor product of the
supports of its two marginals. This is the finite-dimensional support fact
used to discharge the PSD-domain Petz trace positivity for barred mutual
information. -/
theorem matrix_supports_prod_marginals (ρ : State (Prod a b)) :
    Matrix.Supports ρ.matrix (ρ.marginalA.prod ρ.marginalB).matrix := by
  classical
  let ρA : State a := ρ.marginalA
  let ρB : State b := ρ.marginalB
  let UA : Matrix.unitaryGroup a ℂ := ρA.pos.isHermitian.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ := ρB.pos.isHermitian.eigenvectorUnitary
  let UAB : Matrix.unitaryGroup (Prod a b) ℂ :=
    ⟨Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b),
      kronecker_mem_unitaryGroup UA UB⟩
  let M' : CMatrix (Prod a b) := star (UAB : CMatrix (Prod a b)) * ρ.matrix * UAB
  let dA : a → ℝ := fun i => ρA.pos.isHermitian.eigenvalues i
  let dB : b → ℝ := fun j => ρB.pos.isHermitian.eigenvalues j
  let d : Prod a b → ℝ := fun x => dA x.1 * dB x.2
  have hdA_nonneg : ∀ i, 0 ≤ dA i := by
    intro i
    exact ρA.pos.eigenvalues_nonneg i
  have hdB_nonneg : ∀ j, 0 ≤ dB j := by
    intro j
    exact ρB.pos.eigenvalues_nonneg j
  have hd_nonneg : ∀ x, 0 ≤ d x := by
    intro x
    exact mul_nonneg (hdA_nonneg x.1) (hdB_nonneg x.2)
  have hM'pos : M'.PosSemidef := by
    simpa [M', Matrix.star_eq_conjTranspose] using
      ρ.pos.conjTranspose_mul_mul_same (UAB : CMatrix (Prod a b))
  have hptB :
      partialTraceB (a := a) (b := b) M' =
        Matrix.diagonal fun i => ((dA i : ℝ) : ℂ) := by
    have hloc := partialTraceB_local_unitary_conj (a := a) (b := b) ρ.matrix UA UB
    have hdiag :
        star (UA : CMatrix a) * ρA.matrix * (UA : CMatrix a) =
          Matrix.diagonal fun i => ((dA i : ℝ) : ℂ) := by
      have hspec := ρA.pos.isHermitian.spectral_theorem
      -- The spectral theorem is `ρA = UA * D * UAᴴ`; conjugating by `UAᴴ`
      -- gives the diagonal eigenvalue matrix.
      have hρA :
          ρA.matrix =
            (UA : CMatrix a) * (Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)) *
              star (UA : CMatrix a) := by
        simpa [UA, dA, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
          using hspec
      calc
        star (UA : CMatrix a) * ρA.matrix * (UA : CMatrix a)
            = star (UA : CMatrix a) *
                ((UA : CMatrix a) * (Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)) *
                  star (UA : CMatrix a)) * (UA : CMatrix a) := by
                rw [hρA]
        _ = (star (UA : CMatrix a) * (UA : CMatrix a)) *
              (Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)) *
                (star (UA : CMatrix a) * (UA : CMatrix a)) := by
                noncomm_ring
        _ = Matrix.diagonal fun i => ((dA i : ℝ) : ℂ) := by
                rw [Unitary.coe_star_mul_self]
                simp
    simpa [M', UAB, ρA, State.marginalA_matrix] using hloc.trans hdiag
  have hptA :
      partialTraceA (a := a) (b := b) M' =
        Matrix.diagonal fun j => ((dB j : ℝ) : ℂ) := by
    have hloc := partialTraceA_local_unitary_conj (a := a) (b := b) ρ.matrix UA UB
    have hdiag :
        star (UB : CMatrix b) * ρB.matrix * (UB : CMatrix b) =
          Matrix.diagonal fun j => ((dB j : ℝ) : ℂ) := by
      have hspec := ρB.pos.isHermitian.spectral_theorem
      have hρB :
          ρB.matrix =
            (UB : CMatrix b) * (Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)) *
              star (UB : CMatrix b) := by
        simpa [UB, dB, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
          using hspec
      calc
        star (UB : CMatrix b) * ρB.matrix * (UB : CMatrix b)
            = star (UB : CMatrix b) *
                ((UB : CMatrix b) * (Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)) *
                  star (UB : CMatrix b)) * (UB : CMatrix b) := by
                rw [hρB]
        _ = (star (UB : CMatrix b) * (UB : CMatrix b)) *
              (Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)) *
                (star (UB : CMatrix b) * (UB : CMatrix b)) := by
                noncomm_ring
        _ = Matrix.diagonal fun j => ((dB j : ℝ) : ℂ) := by
                rw [Unitary.coe_star_mul_self]
                simp
    simpa [M', UAB, ρB, State.marginalB_matrix] using hloc.trans hdiag
  have hzero : ∀ x : Prod a b, d x = 0 → M' x x = 0 := by
    intro x hdx
    rcases x with ⟨i, j⟩
    have hcases : dA i = 0 ∨ dB j = 0 := by
      exact mul_eq_zero.mp hdx
    have hdiag_re_zero : (M' (i, j) (i, j)).re = 0 := by
      rcases hcases with hAi | hBj
      · have hsum_complex := congrFun (congrFun hptB i) i
        have hsum_re := congrArg Complex.re hsum_complex
        have hsum_zero : (∑ k : b, (M' (i, k) (i, k)).re) = 0 := by
          simpa [partialTraceB, Matrix.diagonal, dA, hAi] using hsum_re
        have hnonneg : ∀ k ∈ (Finset.univ : Finset b), 0 ≤ (M' (i, k) (i, k)).re := by
          intro k _
          exact posSemidef_diagonal_re_nonneg hM'pos (i, k)
        have hle :
            (M' (i, j) (i, j)).re ≤
              ∑ k : b, (M' (i, k) (i, k)).re :=
          Finset.single_le_sum hnonneg (Finset.mem_univ j)
        exact le_antisymm (by simpa [hsum_zero] using hle)
          (posSemidef_diagonal_re_nonneg hM'pos (i, j))
      · have hsum_complex := congrFun (congrFun hptA j) j
        have hsum_re := congrArg Complex.re hsum_complex
        have hsum_zero : (∑ k : a, (M' (k, j) (k, j)).re) = 0 := by
          simpa [partialTraceA, Matrix.diagonal, dB, hBj] using hsum_re
        have hnonneg : ∀ k ∈ (Finset.univ : Finset a), 0 ≤ (M' (k, j) (k, j)).re := by
          intro k _
          exact posSemidef_diagonal_re_nonneg hM'pos (k, j)
        have hle :
            (M' (i, j) (i, j)).re ≤
              ∑ k : a, (M' (k, j) (k, j)).re :=
          Finset.single_le_sum hnonneg (Finset.mem_univ i)
        exact le_antisymm (by simpa [hsum_zero] using hle)
          (posSemidef_diagonal_re_nonneg hM'pos (i, j))
    exact PosSemidef.diag_eq_zero_of_re_eq_zero hM'pos hdiag_re_zero
  have hdiagSupport :
      Matrix.Supports M'
        (Matrix.diagonal fun x : Prod a b => ((d x : ℝ) : ℂ) : CMatrix (Prod a b)) :=
    Matrix.Supports.of_posSemidef_diagonal hM'pos hd_nonneg hzero
  have hconj := Matrix.Supports.unitary_conj hdiagSupport UAB
  have hMback :
      (UAB : CMatrix (Prod a b)) * M' * star (UAB : CMatrix (Prod a b)) =
        ρ.matrix := by
    have hUU : (UAB : CMatrix (Prod a b)) * star (UAB : CMatrix (Prod a b)) = 1 := by
      exact Unitary.coe_mul_star_self UAB
    change (UAB : CMatrix (Prod a b)) *
        (star (UAB : CMatrix (Prod a b)) * ρ.matrix * (UAB : CMatrix (Prod a b))) *
          star (UAB : CMatrix (Prod a b)) = ρ.matrix
    calc
      (UAB : CMatrix (Prod a b)) *
          (star (UAB : CMatrix (Prod a b)) * ρ.matrix * (UAB : CMatrix (Prod a b))) *
            star (UAB : CMatrix (Prod a b))
          =
            ((UAB : CMatrix (Prod a b)) * star (UAB : CMatrix (Prod a b))) *
              ρ.matrix *
                ((UAB : CMatrix (Prod a b)) * star (UAB : CMatrix (Prod a b))) := by
              noncomm_ring
      _ = ρ.matrix := by
              rw [hUU]
              simp
  have hNback :
      (UAB : CMatrix (Prod a b)) *
          (Matrix.diagonal fun x : Prod a b => ((d x : ℝ) : ℂ)) *
          star (UAB : CMatrix (Prod a b)) =
        (ρA.prod ρB).matrix := by
    have hA :
        ρA.matrix =
          (UA : CMatrix a) * (Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)) *
            star (UA : CMatrix a) := by
      simpa [UA, dA, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
        using ρA.pos.isHermitian.spectral_theorem
    have hB :
        ρB.matrix =
          (UB : CMatrix b) * (Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)) *
            star (UB : CMatrix b) := by
      simpa [UB, dB, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
        using ρB.pos.isHermitian.spectral_theorem
    let DA : CMatrix a := Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)
    let DB : CMatrix b := Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)
    have hD :
        (Matrix.diagonal fun x : Prod a b => ((d x : ℝ) : ℂ) : CMatrix (Prod a b)) =
          Matrix.kronecker DA DB := by
      ext x y
      by_cases hxy : x = y
      · subst y
        simp [DA, DB, d, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.diagonal]
      · have hneq : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
          by_cases h1 : x.1 = y.1
          · right
            intro h2
            exact hxy (Prod.ext h1 h2)
          · left
            exact h1
        rcases hneq with hneqA | hneqB
        · simp [DA, DB, d, Matrix.kronecker, Matrix.kroneckerMap_apply,
            Matrix.diagonal, hxy, hneqA]
        · simp [DA, DB, d, Matrix.kronecker, Matrix.kroneckerMap_apply,
            Matrix.diagonal, hxy, hneqB]
    have hUAB :
        (UAB : CMatrix (Prod a b)) =
          Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b) := rfl
    have hstarUAB :
        star (UAB : CMatrix (Prod a b)) =
          Matrix.kronecker (star (UA : CMatrix a)) (star (UB : CMatrix b)) := by
      simpa [UAB, Matrix.star_eq_conjTranspose] using
        Matrix.conjTranspose_kronecker (UA : CMatrix a) (UB : CMatrix b)
    change (UAB : CMatrix (Prod a b)) *
          (Matrix.diagonal fun x : Prod a b => ((d x : ℝ) : ℂ)) *
          star (UAB : CMatrix (Prod a b)) =
        Matrix.kronecker ρA.matrix ρB.matrix
    rw [hD, hUAB, hstarUAB]
    change (Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b) *
          Matrix.kronecker DA DB) *
          Matrix.kronecker (star (UA : CMatrix a)) (star (UB : CMatrix b)) =
        Matrix.kronecker ρA.matrix ρB.matrix
    rw [hA, hB]
    simp [DA, DB, Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  simpa [hMback, hNback, ρA, ρB] using hconj



end State

/-- Unitary conjugation preserves positive semidefiniteness. -/
theorem posSemidef_unitary_conj {A : CMatrix a} (hA : A.PosSemidef)
    (U : Matrix.unitaryGroup a ℂ) :
    (star (U : CMatrix a) * A * (U : CMatrix a)).PosSemidef := by
  simpa [Matrix.mul_assoc] using hA.conjTranspose_mul_mul_same (U : CMatrix a)











/-- The `p`-power trace of a positive semidefinite matrix, `Tr A^p`, as a real
number.  The PSD hypothesis is a parameter so downstream theorem statements
carry their domain explicitly. -/
def psdTracePower (A : CMatrix a) (_hA : A.PosSemidef) (p : ℝ) : ℝ :=
  (CFC.rpow A p).trace.re







section RpowContinuity

open scoped Matrix.Norms.L2Operator

local instance cMatrixNonUnitalCStarAlgebraForSchattenContinuity
    (n : Type*) [Fintype n] [DecidableEq n] :
    NonUnitalCStarAlgebra (Matrix n n ℂ) := ⟨⟩

local instance cMatrixCStarAlgebraForSchattenContinuity
    (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) := ⟨⟩















omit [Fintype a] in
/-- Adding a nonnegative scalar multiple of the identity preserves positive
semidefiniteness. -/
theorem cMatrix_posSemidef_add_nonneg_smul_one_posSemidef
    {A : CMatrix a} (hA : A.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    (A + ε • (1 : CMatrix a)).PosSemidef :=
  Matrix.PosSemidef.add hA (Matrix.PosSemidef.smul Matrix.PosSemidef.one hε)







end RpowContinuity

















/-- Kernel support domination forces zero diagonal entries of the supported
matrix in zero-eigenvalue directions of the supporting PSD matrix. -/
theorem supports_conjugate_diagonal_re_eq_zero
    {M N : CMatrix a} (hN : N.PosSemidef) (hSupport : Matrix.Supports M N)
    {i : a} (hi : hN.isHermitian.eigenvalues i = 0) :
    ((star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
      (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i i).re = 0 := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let v : a → ℂ := ⇑(hN.isHermitian.eigenvectorBasis i)
  have hNv : N.mulVec v = 0 := by
    have h := hN.isHermitian.mulVec_eigenvectorBasis i
    rw [hi] at h
    simpa [v] using h
  have hMv : M.mulVec v = 0 := hSupport v hNv
  have hMU : ∀ k, (M * (U : CMatrix a)) k i = 0 := by
    intro k
    have hk := congrFun hMv k
    simpa [v, U, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using hk
  have hentry :
      (star (U : CMatrix a) * M * (U : CMatrix a)) i i = 0 := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, hMU]
  simpa [U] using congrArg Complex.re hentry

/-- Kernel support domination kills the entire zero-eigenvalue column of the
supported matrix in the supporting PSD matrix's spectral basis.  This
right-support version does not require the supported matrix itself to be PSD. -/
theorem supports_conjugate_entry_eq_zero_of_right_zero
    {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N)
    {i j : a} (hj : hN.isHermitian.eigenvalues j = 0) :
    (star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
      (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i j = 0 := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let v : a → ℂ := ⇑(hN.isHermitian.eigenvectorBasis j)
  have hNv : N.mulVec v = 0 := by
    have h := hN.isHermitian.mulVec_eigenvectorBasis j
    rw [hj] at h
    simpa [v] using h
  have hMv : M.mulVec v = 0 := hSupport v hNv
  have hMU : ∀ k, (M * (U : CMatrix a)) k j = 0 := by
    intro k
    have hk := congrFun hMv k
    simpa [v, U, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using hk
  calc
    (star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
        (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i j =
        (star (U : CMatrix a) * (M * (U : CMatrix a))) i j := by
          simp [U, Matrix.mul_assoc]
    _ = ∑ k, (star (U : CMatrix a)) i k * (M * (U : CMatrix a)) k j := by
          simp [Matrix.mul_apply]
    _ = 0 := by
          simp [hMU]

/-- Kernel support domination plus PSD of the supported matrix kills the
entire row and column in zero-eigenvalue directions of the supporting matrix's
spectral basis. -/
theorem supports_conjugate_entry_eq_zero_of_left_or_right_zero
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N)
    {i j : a}
    (hzero : hN.isHermitian.eigenvalues i = 0 ∨
      hN.isHermitian.eigenvalues j = 0) :
    (star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
      (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i j = 0 := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let M' : CMatrix a := star (U : CMatrix a) * M * (U : CMatrix a)
  have hM' : M'.PosSemidef := by
    simpa [M'] using posSemidef_unitary_conj hM U
  rcases hzero with hi | hj
  · have hdiag :
        (M' i i).re = 0 := by
      simpa [M', U] using
        supports_conjugate_diagonal_re_eq_zero (M := M) (N := N) hN hSupport
          (i := i) hi
    exact (posSemidef_zero_diag_re_zero_row_col hM' hdiag j).1
  · have hdiag :
        (M' j j).re = 0 := by
      simpa [M', U] using
        supports_conjugate_diagonal_re_eq_zero (M := M) (N := N) hN hSupport
          (i := j) hj
    exact (posSemidef_zero_diag_re_zero_row_col hM' hdiag i).2

/-- The spectral support projector of a supporting PSD matrix fixes every PSD
matrix supported by it, on both the left and the right.

This is the finite-dimensional support-compression algebra needed when a
singular reference is first restricted to its support before applying a
full-rank argument. -/
theorem supportProjector_fixes_of_supports
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    let Pi : CMatrix a :=
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
    Pi * M = M ∧ M * Pi = M := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hN.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  let M' : CMatrix a := star (U : CMatrix a) * M * (U : CMatrix a)
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 := by
    simp [U, Unitary.coe_star_mul_self hN.isHermitian.eigenvectorUnitary]
  have hUUstar : (U : CMatrix a) * star (U : CMatrix a) = 1 := by
    simp [U]
  have hPi_spec :
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian =
        (U : CMatrix a) * P * star (U : CMatrix a) := by
    simpa [U, P] using psdInvSqrt_support_eq hN
  have hM_reconstruct : (U : CMatrix a) * M' * star (U : CMatrix a) = M := by
    calc
      (U : CMatrix a) * M' * star (U : CMatrix a)
          = (U : CMatrix a) * (star (U : CMatrix a) * M *
              (U : CMatrix a)) * star (U : CMatrix a) := by rfl
      _ = ((U : CMatrix a) * star (U : CMatrix a)) * M *
            ((U : CMatrix a) * star (U : CMatrix a)) := by noncomm_ring
      _ = M := by simp [hUUstar]
  have hP_left : P * M' = M' := by
    ext i j
    by_cases hi : 0 < hN.isHermitian.eigenvalues i
    · simp [P, Matrix.mul_apply, Matrix.diagonal, hi]
    · have hzero : hN.isHermitian.eigenvalues i = 0 := by
        have hnn := hN.eigenvalues_nonneg i
        exact le_antisymm (not_lt.mp hi) hnn
      have hMij : M' i j = 0 := by
        simpa [M', U] using
          supports_conjugate_entry_eq_zero_of_left_or_right_zero
            (M := M) (N := N) hM hN hSupport (i := i) (j := j)
            (Or.inl hzero)
      simp [P, Matrix.mul_apply, Matrix.diagonal, hi, hMij]
  have hP_right : M' * P = M' := by
    ext i j
    by_cases hj : 0 < hN.isHermitian.eigenvalues j
    · simp [P, Matrix.mul_apply, Matrix.diagonal, hj]
    · have hzero : hN.isHermitian.eigenvalues j = 0 := by
        have hnn := hN.eigenvalues_nonneg j
        exact le_antisymm (not_lt.mp hj) hnn
      have hMij : M' i j = 0 := by
        simpa [M', U] using
          supports_conjugate_entry_eq_zero_of_left_or_right_zero
            (M := M) (N := N) hM hN hSupport (i := i) (j := j)
            (Or.inr hzero)
      simp [P, Matrix.mul_apply, Matrix.diagonal, hj, hMij]
  constructor
  · calc
      (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian) * M
          = ((U : CMatrix a) * P * star (U : CMatrix a)) *
              ((U : CMatrix a) * M' * star (U : CMatrix a)) := by
                rw [hPi_spec, hM_reconstruct]
      _ = (U : CMatrix a) * (P * M') * star (U : CMatrix a) := by
            calc
              ((U : CMatrix a) * P * star (U : CMatrix a)) *
                  ((U : CMatrix a) * M' * star (U : CMatrix a))
                  = (U : CMatrix a) * P * (star (U : CMatrix a) *
                      (U : CMatrix a)) * M' * star (U : CMatrix a) := by
                    noncomm_ring
              _ = (U : CMatrix a) * P * 1 * M' * star (U : CMatrix a) := by
                    rw [hUstarU]
              _ = (U : CMatrix a) * (P * M') * star (U : CMatrix a) := by
                    noncomm_ring
      _ = M := by
            rw [hP_left, hM_reconstruct]
  · calc
      M * (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian)
          = ((U : CMatrix a) * M' * star (U : CMatrix a)) *
              ((U : CMatrix a) * P * star (U : CMatrix a)) := by
                rw [hPi_spec, hM_reconstruct]
      _ = (U : CMatrix a) * (M' * P) * star (U : CMatrix a) := by
            calc
              ((U : CMatrix a) * M' * star (U : CMatrix a)) *
                  ((U : CMatrix a) * P * star (U : CMatrix a))
                  = (U : CMatrix a) * M' * (star (U : CMatrix a) *
                      (U : CMatrix a)) * P * star (U : CMatrix a) := by
                    noncomm_ring
              _ = (U : CMatrix a) * M' * 1 * P * star (U : CMatrix a) := by
                    rw [hUstarU]
              _ = (U : CMatrix a) * (M' * P) * star (U : CMatrix a) := by
                    noncomm_ring
      _ = M := by
            rw [hP_right, hM_reconstruct]



/-- The spectral support projector fixes every matrix supported by a PSD
reference on the right.  Unlike `supportProjector_fixes_of_supports`, this
single-sided form does not require the supported matrix to be PSD. -/
theorem supportProjector_right_fixes_of_supports
    {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    let Pi : CMatrix a :=
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
    M * Pi = M := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hN.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  let M' : CMatrix a := star (U : CMatrix a) * M * (U : CMatrix a)
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 := by
    simp [U, Unitary.coe_star_mul_self hN.isHermitian.eigenvectorUnitary]
  have hUUstar : (U : CMatrix a) * star (U : CMatrix a) = 1 := by
    simp [U]
  have hPi_spec :
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian =
        (U : CMatrix a) * P * star (U : CMatrix a) := by
    simpa [U, P] using psdInvSqrt_support_eq hN
  have hM_reconstruct : (U : CMatrix a) * M' * star (U : CMatrix a) = M := by
    calc
      (U : CMatrix a) * M' * star (U : CMatrix a)
          = (U : CMatrix a) * (star (U : CMatrix a) * M *
              (U : CMatrix a)) * star (U : CMatrix a) := by rfl
      _ = ((U : CMatrix a) * star (U : CMatrix a)) * M *
            ((U : CMatrix a) * star (U : CMatrix a)) := by noncomm_ring
      _ = M := by simp [hUUstar]
  have hP_right : M' * P = M' := by
    ext i j
    by_cases hj : 0 < hN.isHermitian.eigenvalues j
    · simp [P, Matrix.mul_apply, Matrix.diagonal, hj]
    · have hzero : hN.isHermitian.eigenvalues j = 0 := by
        have hnn := hN.eigenvalues_nonneg j
        exact le_antisymm (not_lt.mp hj) hnn
      have hMij : M' i j = 0 := by
        simpa [M', U] using
          supports_conjugate_entry_eq_zero_of_right_zero
            (M := M) (N := N) hN hSupport (i := i) (j := j) hzero
      simp [P, Matrix.mul_apply, Matrix.diagonal, hj, hMij]
  calc
    M * (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian)
        = ((U : CMatrix a) * M' * star (U : CMatrix a)) *
            ((U : CMatrix a) * P * star (U : CMatrix a)) := by
              rw [hPi_spec, hM_reconstruct]
    _ = (U : CMatrix a) * (M' * P) * star (U : CMatrix a) := by
          calc
            ((U : CMatrix a) * M' * star (U : CMatrix a)) *
                ((U : CMatrix a) * P * star (U : CMatrix a))
                = (U : CMatrix a) * M' * (star (U : CMatrix a) *
                    (U : CMatrix a)) * P * star (U : CMatrix a) := by
                  noncomm_ring
            _ = (U : CMatrix a) * M' * 1 * P * star (U : CMatrix a) := by
                  rw [hUstarU]
            _ = (U : CMatrix a) * (M' * P) * star (U : CMatrix a) := by
                  noncomm_ring
    _ = M := by
          rw [hP_right, hM_reconstruct]

/-- The spectral support projector of a PSD matrix is supported by that PSD
matrix. -/
theorem supportProjector_supports
    (N : CMatrix a) (hN : N.PosSemidef) :
    Matrix.Supports
      (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian)
      N := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let d : a → ℝ := fun i => hN.isHermitian.eigenvalues i
  let p : a → ℝ := fun i => if 0 < hN.isHermitian.eigenvalues i then 1 else 0
  let D : CMatrix a :=
    Matrix.diagonal fun i => ((d i : ℝ) : ℂ)
  let P : CMatrix a := Matrix.diagonal (fun i =>
    ((p i : ℝ) : ℂ))
  have hN_spec : N = (U : CMatrix a) * D * star (U : CMatrix a) := by
    simpa [U, D, d, Matrix.IsHermitian.spectral_theorem,
      Unitary.conjStarAlgAut_apply]
      using hN.isHermitian.spectral_theorem
  have hPi_spec :
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian =
        (U : CMatrix a) * P * star (U : CMatrix a) := by
    have hP :
        P = Matrix.diagonal (fun i =>
          if 0 < hN.isHermitian.eigenvalues i then (1 : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : 0 < hN.isHermitian.eigenvalues i
        · simp [P, p, hi]
        · simp [P, p, hi]
      · simp [P, Matrix.diagonal, hij]
    rw [hP]
    simpa [U] using psdInvSqrt_support_eq hN
  have hdiag : Matrix.Supports P D := by
    change Matrix.Supports
      (Matrix.diagonal fun i => ((p i : ℝ) : ℂ))
      (Matrix.diagonal fun i => ((d i : ℝ) : ℂ))
    apply Matrix.Supports.diagonal_of_real_zero_imp_zero
    intro i hi
    have hnot : ¬ 0 < hN.isHermitian.eigenvalues i := by
      change hN.isHermitian.eigenvalues i = 0 at hi
      rw [hi]
      exact lt_irrefl 0
    simp [p, d, hi]
  have hconj := Matrix.Supports.unitary_conj hdiag U
  change Matrix.Supports
      ((U : CMatrix a) * P * star (U : CMatrix a))
      ((U : CMatrix a) * D * star (U : CMatrix a)) at hconj
  rw [← hPi_spec, ← hN_spec] at hconj
  exact hconj

/-- The positive spectral support indices of a PSD matrix.  Compressing to
this subtype turns the reference into a positive-definite matrix on its
support. -/
def psdSupportIndex (N : CMatrix a) (hN : N.PosSemidef) : Type u :=
  {i : a // 0 < hN.isHermitian.eigenvalues i}

instance psdSupportIndex_fintype (N : CMatrix a) (hN : N.PosSemidef) :
    Fintype (psdSupportIndex N hN) := by
  unfold psdSupportIndex
  infer_instance

instance psdSupportIndex_decidableEq (N : CMatrix a) (hN : N.PosSemidef) :
    DecidableEq (psdSupportIndex N hN) := by
  unfold psdSupportIndex
  infer_instance

/-- The rectangular isometry whose columns are the eigenvectors of the
positive spectral support of a PSD matrix. -/
def psdSupportIsometry (N : CMatrix a) (hN : N.PosSemidef) :
    Matrix a (psdSupportIndex N hN) ℂ :=
  fun row idx => (hN.isHermitian.eigenvectorUnitary : CMatrix a) row idx.1

/-- The support-column matrix is an isometry. -/
theorem psdSupportIsometry_isometry (N : CMatrix a) (hN : N.PosSemidef) :
    Matrix.conjTranspose (psdSupportIsometry N hN) *
        psdSupportIsometry N hN =
      (1 : CMatrix (psdSupportIndex N hN)) := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  ext i j
  have h :=
    congrArg (fun M : CMatrix a => M i.1 j.1)
      (Unitary.coe_star_mul_self U)
  by_cases hij : i = j
  · subst j
    simpa [psdSupportIsometry, U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] using h
  · have hval : (i : psdSupportIndex N hN).1 ≠ j.1 := by
      intro hraw
      exact hij (Subtype.ext hraw)
    simpa [psdSupportIsometry, U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, hij, hval] using h

/-- The range projection of the support isometry is the spectral support
projector of the PSD matrix. -/
theorem psdSupportIsometry_mul_conjTranspose_eq_supportProjector
    (N : CMatrix a) (hN : N.PosSemidef) :
    psdSupportIsometry N hN *
        Matrix.conjTranspose (psdSupportIsometry N hN) =
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hN.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  have hPi_spec :
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian =
        (U : CMatrix a) * P * star (U : CMatrix a) := by
    simpa [U, P] using psdInvSqrt_support_eq hN
  rw [hPi_spec]
  ext i j
  let f : a → ℂ := fun x =>
    (U : CMatrix a) i x * star ((U : CMatrix a) j x)
  have hsub :
      (∑ x : psdSupportIndex N hN,
          (U : CMatrix a) i x.1 * star ((U : CMatrix a) j x.1)) =
        ∑ x ∈ (Finset.univ : Finset a) with
          0 < hN.isHermitian.eigenvalues x, f x := by
    simpa [f] using
      (Finset.sum_subtype_eq_sum_filter
        (s := (Finset.univ : Finset a))
        (p := fun x => 0 < hN.isHermitian.eigenvalues x)
        (f := f))
  simp only [psdSupportIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal, P, U]
  rw [hsub]
  simp [Finset.sum_filter, f, U]

/-- Compression to the positive spectral support of a PSD reference. -/
def psdSupportCompress (N : CMatrix a) (hN : N.PosSemidef)
    (M : CMatrix a) : CMatrix (psdSupportIndex N hN) :=
  Matrix.conjTranspose (psdSupportIsometry N hN) * M *
    psdSupportIsometry N hN

/-- Support compression preserves positive semidefiniteness. -/
theorem psdSupportCompress_posSemidef
    (N : CMatrix a) (hN : N.PosSemidef)
    {M : CMatrix a} (hM : M.PosSemidef) :
    (psdSupportCompress N hN M).PosSemidef := by
  simpa [psdSupportCompress] using
    Matrix.PosSemidef.conjTranspose_mul_mul_same hM
      (psdSupportIsometry N hN)



/-- Embedding into the positive spectral support preserves trace. -/
theorem psdSupportIsometry_conj_trace
    (N : CMatrix a) (hN : N.PosSemidef)
    (X : CMatrix (psdSupportIndex N hN)) :
    (psdSupportIsometry N hN * X *
        Matrix.conjTranspose (psdSupportIsometry N hN)).trace = X.trace := by
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  calc
    (V * X * Matrix.conjTranspose V).trace =
        ((V * X) * Matrix.conjTranspose V).trace := by
          simp [Matrix.mul_assoc]
    _ = (Matrix.conjTranspose V * (V * X)).trace := by
          rw [Matrix.trace_mul_comm]
    _ = ((Matrix.conjTranspose V * V) * X).trace := by
          simp [Matrix.mul_assoc]
    _ = X.trace := by
          rw [psdSupportIsometry_isometry N hN]
          simp

/-- Operators embedded into the positive spectral support of a PSD reference
are supported by that reference. -/
theorem psdSupportIsometry_conj_supports
    (N : CMatrix a) (hN : N.PosSemidef)
    (X : CMatrix (psdSupportIndex N hN)) :
    Matrix.Supports
      (psdSupportIsometry N hN * X *
        Matrix.conjTranspose (psdSupportIsometry N hN))
      N := by
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  let Pi : CMatrix a :=
    psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
  have hVV : V * Matrix.conjTranspose V = Pi := by
    simpa [V, Pi] using
      psdSupportIsometry_mul_conjTranspose_eq_supportProjector N hN
  have hfix : (V * X * Matrix.conjTranspose V) * Pi =
      V * X * Matrix.conjTranspose V := by
    calc
      (V * X * Matrix.conjTranspose V) * Pi =
          (V * X * Matrix.conjTranspose V) *
            (V * Matrix.conjTranspose V) := by rw [hVV]
      _ = V * X * (Matrix.conjTranspose V * V) * Matrix.conjTranspose V := by
            simp [Matrix.mul_assoc]
      _ = V * X * Matrix.conjTranspose V := by
            rw [psdSupportIsometry_isometry N hN]
            simp [Matrix.mul_assoc]
  have hMPi :
      Matrix.Supports (V * X * Matrix.conjTranspose V) Pi :=
    Matrix.Supports.of_mul_right_eq_self hfix
  have hPiN : Matrix.Supports Pi N := by
    simpa [Pi] using supportProjector_supports N hN
  exact Matrix.Supports.trans hMPi hPiN

/-- A matrix supported by `N` is exactly recovered after compression to the
positive spectral support of `N` and re-embedding by the support isometry. -/
theorem psdSupportCompress_reconstruct_of_supports
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
    V * psdSupportCompress N hN M * Matrix.conjTranspose V = M := by
  classical
  dsimp
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  let Pi : CMatrix a :=
    psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
  have hVV : V * Matrix.conjTranspose V = Pi := by
    simpa [V, Pi] using
      psdSupportIsometry_mul_conjTranspose_eq_supportProjector N hN
  have hfix :=
    supportProjector_fixes_of_supports (M := M) (N := N) hM hN hSupport
  calc
    V * psdSupportCompress N hN M * Matrix.conjTranspose V
        = (V * Matrix.conjTranspose V) * M *
            (V * Matrix.conjTranspose V) := by
          simp [psdSupportCompress, V, Matrix.mul_assoc]
    _ = Pi * M * Pi := by rw [hVV]
    _ = M := by
          rw [show Pi * M = M from by simpa [Pi] using hfix.1]
          rw [show M * Pi = M from by simpa [Pi] using hfix.2]

/-- Compression to the positive spectral support preserves trace for supported
PSD matrices. -/
theorem psdSupportCompress_trace_of_supports
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    (psdSupportCompress N hN M).trace = M.trace := by
  classical
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  have hrec :
      V * psdSupportCompress N hN M * Matrix.conjTranspose V = M := by
    simpa [V] using
      psdSupportCompress_reconstruct_of_supports
        (M := M) (N := N) hM hN hSupport
  have htrace := congrArg Matrix.trace hrec
  rw [Matrix.trace_mul_cycle, psdSupportIsometry_isometry, Matrix.one_mul] at htrace
  exact htrace

/-- Compression to the positive support preserves trace for any matrix with
right support contained in the PSD reference. -/
theorem psdSupportCompress_trace_of_supports_right
    {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    (psdSupportCompress N hN M).trace = M.trace := by
  classical
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  let Pi : CMatrix a :=
    psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
  have hVV : V * Matrix.conjTranspose V = Pi := by
    simpa [V, Pi] using
      psdSupportIsometry_mul_conjTranspose_eq_supportProjector N hN
  have hright : M * Pi = M := by
    simpa [Pi] using
      supportProjector_right_fixes_of_supports (M := M) (N := N) hN hSupport
  calc
    (psdSupportCompress N hN M).trace =
        (Matrix.conjTranspose V * M * V).trace := by
          rfl
    _ = ((V * Matrix.conjTranspose V) * M).trace := by
          rw [Matrix.trace_mul_cycle]
    _ = (M * (V * Matrix.conjTranspose V)).trace := by
          rw [Matrix.trace_mul_comm]
    _ = (M * Pi).trace := by
          rw [hVV]
    _ = M.trace := by
          rw [hright]



/-- A PSD reference is reconstructed from its support compression. -/
theorem psdSupportCompress_reconstruct_self
    (N : CMatrix a) (hN : N.PosSemidef) :
    let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
    V * psdSupportCompress N hN N * Matrix.conjTranspose V = N := by
  exact
    psdSupportCompress_reconstruct_of_supports
      (M := N) (N := N) hN hN (Matrix.Supports.refl N)





/-- Compressing a PSD matrix to its own positive spectral support gives the
diagonal matrix of strictly positive eigenvalues. -/
theorem psdSupportCompress_self_eq_diagonal
    (N : CMatrix a) (hN : N.PosSemidef) :
    psdSupportCompress N hN N =
      (Matrix.diagonal fun i : psdSupportIndex N hN =>
        ((hN.isHermitian.eigenvalues i.1 : ℝ) : ℂ)) := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let D : CMatrix a :=
    Matrix.diagonal fun i => ((hN.isHermitian.eigenvalues i : ℝ) : ℂ)
  have hspec :
      N = (U : CMatrix a) * D * star (U : CMatrix a) := by
    simpa [U, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hN.isHermitian.spectral_theorem
  have hdiag :
      star (U : CMatrix a) * N * (U : CMatrix a) = D := by
    have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 := by
      simp [U]
    calc
      star (U : CMatrix a) * N * (U : CMatrix a)
          = star (U : CMatrix a) *
              ((U : CMatrix a) * D * star (U : CMatrix a)) *
                (U : CMatrix a) := by rw [hspec]
      _ = (star (U : CMatrix a) * (U : CMatrix a)) * D *
            (star (U : CMatrix a) * (U : CMatrix a)) := by
            noncomm_ring
      _ = D := by simp [hUstarU]
  ext i j
  have hentry :=
    congrArg (fun M : CMatrix a => M i.1 j.1) hdiag
  by_cases hij : i = j
  · subst j
    simpa [psdSupportCompress, psdSupportIsometry, U, D, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.one_apply] using hentry
  · have hval : (i : psdSupportIndex N hN).1 ≠ j.1 := by
      intro hraw
      exact hij (Subtype.ext hraw)
    simpa [psdSupportCompress, psdSupportIsometry, U, D, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.one_apply, hij, hval]
      using hentry

/-- A PSD reference becomes positive definite after compression to its
positive spectral support. -/
theorem psdSupportCompress_self_posDef
    (N : CMatrix a) (hN : N.PosSemidef) :
    (psdSupportCompress N hN N).PosDef := by
  rw [psdSupportCompress_self_eq_diagonal]
  rw [Matrix.posDef_diagonal_iff]
  intro i
  change 0 < ((hN.isHermitian.eigenvalues i.1 : ℝ) : ℂ)
  exact_mod_cast i.2

/-- A state supported by a PSD reference compresses to a state on the
reference's positive spectral support. -/
noncomputable def psdSupportCompressedState
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    State (psdSupportIndex σ hσ) where
  matrix := psdSupportCompress σ hσ ρ.matrix
  pos := psdSupportCompress_posSemidef σ hσ ρ.pos
  trace_eq_one := by
    have htrace :=
      psdSupportCompress_trace_of_supports
        (M := ρ.matrix) (N := σ) ρ.pos hσ hSupport
    simpa [htrace] using ρ.trace_eq_one

@[simp]
theorem psdSupportCompressedState_matrix
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    (psdSupportCompressedState ρ hσ hSupport).matrix =
      psdSupportCompress σ hσ ρ.matrix := rfl

theorem psdSupportCompressedState_reference_posDef
    {σ : CMatrix a} (hσ : σ.PosSemidef) :
    (psdSupportCompress σ hσ σ).PosDef :=
  psdSupportCompress_self_posDef σ hσ







@[simp]
theorem psdTracePower_eq (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) :
    psdTracePower A hA p = (CFC.rpow A p).trace.re :=
  rfl

/-- PSD power traces are nonnegative. -/
theorem psdTracePower_nonneg (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) :
    0 ≤ psdTracePower A hA p :=
  (Matrix.PosSemidef.trace_nonneg (cMatrix_rpow_posSemidef (A := A) (s := p) hA)).1












/-- The first power trace is the ordinary trace. -/
@[simp]
theorem psdTracePower_one (A : CMatrix a) (hA : A.PosSemidef) :
    psdTracePower A hA (1 : ℝ) = A.trace.re := by
  simp [psdTracePower, CFC.rpow_one A (ha := Matrix.nonneg_iff_posSemidef.mpr hA)]

@[simp]
theorem psdTracePower_two (A : CMatrix a) (hA : A.PosSemidef) :
    psdTracePower A hA (2 : ℝ) = (A * A).trace.re := by
  rw [psdTracePower]
  have hpow : CFC.rpow A (2 : ℝ) = A * A := by
    simpa [pow_two] using
      (CFC.rpow_natCast A 2 (Matrix.nonneg_iff_posSemidef.mpr hA))
  rw [hpow]

/-- A mathematically valid order for a finite-dimensional Schatten norm. -/
def SchattenOrder := {p : ℝ // 0 < p}

namespace SchattenOrder

instance : Coe SchattenOrder ℝ := ⟨fun p => p.1⟩

/-- Construct a safe Schatten order from an explicit positivity proof. -/
def ofPositive {p : ℝ} (hp : 0 < p) : SchattenOrder := ⟨p, hp⟩

/-- Construct a safe Schatten order from the common stronger hypothesis `1 < p`. -/
def ofOneLt {p : ℝ} (hp : 1 < p) : SchattenOrder :=
  ⟨p, lt_trans zero_lt_one hp⟩

/-- Schatten order one. -/
def one : SchattenOrder := ⟨1, zero_lt_one⟩

/-- Schatten order two. -/
def two : SchattenOrder := ⟨2, by norm_num⟩

@[simp]
theorem coe_one : (one : ℝ) = 1 := rfl

@[simp]
theorem coe_two : (two : ℝ) = 2 := rfl

@[simp]
theorem coe_ofPositive {p : ℝ} (hp : 0 < p) :
    (ofPositive hp : ℝ) = p := rfl

@[simp]
theorem coe_ofOneLt {p : ℝ} (hp : 1 < p) :
    (ofOneLt hp : ℝ) = p := rfl

end SchattenOrder

/-- The unconstrained spectral expression underlying the PSD Schatten norm.

This helper is intentionally kept under `QIT.Internal`: at nonpositive orders
it is a totalized real expression, not a source-faithful Schatten norm. -/
def Internal.psdSchattenExpression
    (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) : ℝ :=
  Real.rpow (psdTracePower A hA p) (1 / p)

/-- The Schatten `p`-norm of a positive semidefinite matrix at a positive order. -/
def psdSchattenPNorm
    (A : CMatrix a) (hA : A.PosSemidef) (p : SchattenOrder) : ℝ :=
  Internal.psdSchattenExpression A hA p

/-- The Schatten `p`-norm of a general finite-dimensional operator, defined
through its absolute value `sqrt (Lᴴ * L)`. -/
def schattenPNorm (L : CMatrix a) (p : SchattenOrder) : ℝ :=
  psdSchattenPNorm (psdSqrt (Matrix.conjTranspose L * L))
    (psdSqrt_pos (Matrix.conjTranspose L * L)) p

@[simp]
theorem psdSchattenPNorm_eq (A : CMatrix a) (hA : A.PosSemidef) (p : SchattenOrder) :
    psdSchattenPNorm A hA p =
      Real.rpow ((CFC.rpow A (p : ℝ)).trace.re) (1 / (p : ℝ)) :=
  rfl



















/-- At `p = 1`, the PSD Schatten expression is the real trace. -/
@[simp]
theorem psdSchattenPNorm_one (A : CMatrix a) (hA : A.PosSemidef) :
    psdSchattenPNorm A hA SchattenOrder.one = A.trace.re := by
  change Real.rpow (psdTracePower A hA (1 : ℝ)) (1 / (1 : ℝ)) = A.trace.re
  rw [psdTracePower_one]
  simp [Real.rpow_one]

/-- At `p = 2`, the PSD Schatten norm is the square root of the quadratic trace. -/
@[simp]
theorem psdSchattenPNorm_two (A : CMatrix a) (hA : A.PosSemidef) :
    psdSchattenPNorm A hA SchattenOrder.two = Real.sqrt ((A * A).trace.re) := by
  change Real.rpow (psdTracePower A hA (2 : ℝ)) (1 / (2 : ℝ)) =
    Real.sqrt ((A * A).trace.re)
  rw [psdTracePower_two]
  exact (Real.sqrt_eq_rpow _).symm



/-- The order-one Schatten norm is the trace norm. -/
@[simp]
theorem schattenPNorm_one (L : CMatrix a) :
    schattenPNorm L SchattenOrder.one = traceNorm L := by
  rw [schattenPNorm, psdSchattenPNorm_one]
  rfl

/-- The order-two Schatten norm is the Frobenius/Hilbert--Schmidt norm. -/
@[simp]
theorem schattenPNorm_two (L : CMatrix a) :
    schattenPNorm L SchattenOrder.two =
      Real.sqrt ((Matrix.conjTranspose L * L).trace.re) := by
  rw [schattenPNorm, psdSchattenPNorm_two,
    psdSqrt_mul_self_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self L)]







































/-- The normalized PSD optimizer for the reverse-Holder side when
`Tr M^p > 0`, written in an eigenbasis of `M`. -/
def psdTraceReverseHolderOptimizer
    (M : CMatrix a) (hM : M.PosSemidef) (p : ℝ) : CMatrix a :=
  let U : Matrix.unitaryGroup a ℂ := hM.isHermitian.eigenvectorUnitary
  let S : ℝ := psdTracePower M hM p
  (U : CMatrix a) *
    Matrix.diagonal
      (fun i => (((hM.isHermitian.eigenvalues i ^ p) / S : ℝ) : ℂ)) *
    star (U : CMatrix a)









































/-- PSD `q`-unit-ball trace values paired with a fixed PSD matrix. -/
def psdTraceHolderUnitBallValueSet (M : CMatrix a) (q : ℝ) : Set ℝ :=
  {x | ∃ B : CMatrix a, ∃ hB : B.PosSemidef,
    psdTracePower B hB q ≤ 1 ∧ x = ((M * B).trace).re}





















end

end QIT


