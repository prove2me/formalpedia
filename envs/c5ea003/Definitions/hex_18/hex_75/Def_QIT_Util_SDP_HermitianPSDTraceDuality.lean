-- Prove2me | Definitions.hex_18.hex_75.Def_QIT_Util_SDP_HermitianPSDTraceDuality
-- name    : QIT_Util_SDP_HermitianPSDTraceDuality
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:05.001734+00:00
-- url     : https://prove2.me/theorems/18750ce9-679c-5898-b859-510cd58fd6f5
-- title:
--   Hermitian PSD trace-pairing duality
-- statement:
--   This module provides the real Hilbert-space layer on Hermitian complex matrices
--   used by the SDP/conic-duality route.  The public API represents continuous real
--   linear functionals on Hermitian matrices by trace pairing against a Hermitian
--   matrix, and upgrades positive functionals on the PSD cone to PSD
--   representatives.
--
--   The ambient bridge starts from an arbitrary continuous real functional on the
--   ambient `CMatrix n` space, restricts it to Hermitian matrices, and extracts a
--   positive-semidefinite Hermitian trace-pairing representative. ## Matrix-level PSD trace-pairing support ## Hermitian matrices as a real Hilbert space
--
--   The trace product of two PSD matrices is nonnegative in real part. Hermitian complex matrices as a dedicated real Hilbert-space wrapper. The additive inclusion of Hermitian matrices into ambient complex matrices.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/SDP/HermitianPSDTraceDuality.lean

import Definitions.hex_6e.hex_a3.Def_QIT_Core_Pure
import Definitions.hex_78.hex_1c.Def_QIT_Util_Matrix_PosSqrt
import Definitions.hex_5b.hex_79.Def_QIT_Util_SDP_PSDCone
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Hermitian PSD trace-pairing duality

This module provides the real Hilbert-space layer on Hermitian complex matrices
used by the SDP/conic-duality route.  The public API represents continuous real
linear functionals on Hermitian matrices by trace pairing against a Hermitian
matrix, and upgrades positive functionals on the PSD cone to PSD
representatives.

The ambient bridge starts from an arbitrary continuous real functional on the
ambient `CMatrix n` space, restricts it to Hermitian matrices, and extracts a
positive-semidefinite Hermitian trace-pairing representative.
-/


open scoped ComplexOrder MatrixOrder
open Matrix Complex

namespace QIT

universe u

noncomputable section

variable {n : Type u} [Fintype n] [DecidableEq n]

/-! ## Matrix-level PSD trace-pairing support -/





/-- The trace product of two PSD matrices is nonnegative in real part. -/
theorem cMatrix_trace_mul_posSemidef_re_nonneg {A B : CMatrix n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ((A * B).trace).re := by
  let S := psdSqrt A
  have hpsd : (S * B * S).PosSemidef := by
    have h := hB.mul_mul_conjTranspose_same S
    dsimp [S] at h
    rw [psdSqrt_isHermitian A] at h
    exact h
  have htrace : 0 ≤ (S * B * S).trace :=
    Matrix.PosSemidef.trace_nonneg hpsd
  have hEq : (A * B).trace = (S * B * S).trace := by
    have hsqrt : S * S = A := by
      simpa [S] using psdSqrt_mul_self_of_posSemidef hA
    rw [← hsqrt]
    calc
      ((S * S) * B).trace = (S * (S * B)).trace := by
        rw [Matrix.mul_assoc]
      _ = ((S * B) * S).trace := by
        rw [Matrix.trace_mul_comm]
      _ = (S * B * S).trace := by
        rw [Matrix.mul_assoc]
  rw [hEq]
  exact htrace.1







/-! ## Hermitian matrices as a real Hilbert space -/

/-- Hermitian complex matrices as a dedicated real Hilbert-space wrapper. -/
structure HermitianMatrix (n : Type u) [Fintype n] [DecidableEq n] where
  val : CMatrix n
  isHermitian : val.IsHermitian

namespace HermitianMatrix

instance : Coe (HermitianMatrix n) (CMatrix n) := ⟨HermitianMatrix.val⟩

@[ext]
theorem ext {X Y : HermitianMatrix n} (h : X.val = Y.val) : X = Y := by
  cases X with
  | mk X hX =>
  cases Y with
  | mk Y hY =>
  simp only at h
  subst h
  rfl

instance : Zero (HermitianMatrix n) := ⟨⟨0, Matrix.isHermitian_zero⟩⟩

instance : Add (HermitianMatrix n) :=
  ⟨fun X Y => ⟨X.val + Y.val, X.isHermitian.add Y.isHermitian⟩⟩

instance : Neg (HermitianMatrix n) :=
  ⟨fun X => ⟨-X.val, X.isHermitian.neg⟩⟩

instance : Sub (HermitianMatrix n) :=
  ⟨fun X Y => ⟨X.val - Y.val, X.isHermitian.sub Y.isHermitian⟩⟩

instance : SMul ℕ (HermitianMatrix n) :=
  ⟨fun k X => ⟨k • X.val, X.isHermitian.smul (IsSelfAdjoint.all k)⟩⟩

instance : SMul ℤ (HermitianMatrix n) :=
  ⟨fun k X => ⟨k • X.val, X.isHermitian.smul (IsSelfAdjoint.all k)⟩⟩

instance : SMul ℝ (HermitianMatrix n) :=
  ⟨fun c X => ⟨c • X.val, X.isHermitian.smul (IsSelfAdjoint.all c)⟩⟩

@[simp]
theorem val_zero : (0 : HermitianMatrix n).val = 0 := rfl

@[simp]
theorem val_add (X Y : HermitianMatrix n) : (X + Y).val = X.val + Y.val := rfl

@[simp]
theorem val_neg (X : HermitianMatrix n) : (-X).val = -X.val := rfl

@[simp]
theorem val_sub (X Y : HermitianMatrix n) : (X - Y).val = X.val - Y.val := rfl

@[simp]
theorem val_nsmul (k : ℕ) (X : HermitianMatrix n) : (k • X).val = k • X.val := rfl

@[simp]
theorem val_zsmul (k : ℤ) (X : HermitianMatrix n) : (k • X).val = k • X.val := rfl

@[simp]
theorem val_smul (c : ℝ) (X : HermitianMatrix n) : (c • X).val = c • X.val := rfl

theorem val_injective : Function.Injective (fun X : HermitianMatrix n => X.val) :=
  fun _ _ h => ext h

instance : AddCommGroup (HermitianMatrix n) :=
  Function.Injective.addCommGroup (fun X : HermitianMatrix n => X.val) val_injective
    val_zero val_add val_neg val_sub (fun X k => val_nsmul k X) (fun X k => val_zsmul k X)

/-- The additive inclusion of Hermitian matrices into ambient complex matrices. -/
def toCMatrixAddMonoidHom : HermitianMatrix n →+ CMatrix n where
  toFun X := X.val
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ (HermitianMatrix n) :=
  Function.Injective.module ℝ (toCMatrixAddMonoidHom (n := n)) val_injective
    (by intro _ _; rfl)

/-- The real-linear inclusion of Hermitian matrices into ambient complex matrices. -/
def toCMatrixLinear : HermitianMatrix n →ₗ[ℝ] CMatrix n where
  toFun X := X.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toCMatrixLinear_injective :
    Function.Injective (toCMatrixLinear : HermitianMatrix n →ₗ[ℝ] CMatrix n) :=
  val_injective

local instance ambientNormedAddCommGroup : NormedAddCommGroup (CMatrix n) :=
  Matrix.toMatrixNormedAddCommGroup (1 : CMatrix n) Matrix.PosDef.one

local instance ambientComplexInnerProductSpace : InnerProductSpace ℂ (CMatrix n) :=
  Matrix.toMatrixInnerProductSpace (1 : CMatrix n) Matrix.PosSemidef.one

local instance ambientRealInnerProductSpace : InnerProductSpace ℝ (CMatrix n) :=
  InnerProductSpace.complexToReal

local instance ambientNormedSpaceReal : NormedSpace ℝ (CMatrix n) :=
  inferInstance

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HermitianMatrix n) :=
  NormedAddCommGroup.induced (HermitianMatrix n) (CMatrix n)
    (toCMatrixAddMonoidHom (n := n)) val_injective

noncomputable instance instNormedSpaceReal : NormedSpace ℝ (HermitianMatrix n) :=
  NormedSpace.induced ℝ (HermitianMatrix n) (CMatrix n)
    (toCMatrixLinear : HermitianMatrix n →ₗ[ℝ] CMatrix n)

noncomputable instance instInnerProductSpaceReal : InnerProductSpace ℝ (HermitianMatrix n) :=
  InnerProductSpace.induced (toCMatrixLinear : HermitianMatrix n →ₗ[ℝ] CMatrix n)

noncomputable instance instFiniteDimensionalReal : FiniteDimensional ℝ (HermitianMatrix n) :=
  FiniteDimensional.of_injective
    (toCMatrixLinear : HermitianMatrix n →ₗ[ℝ] CMatrix n) toCMatrixLinear_injective

noncomputable instance instCompleteSpace : CompleteSpace (HermitianMatrix n) :=
  FiniteDimensional.complete ℝ (HermitianMatrix n)

end HermitianMatrix

/-- The real trace pairing on Hermitian matrices. -/
def tracePairing (T X : HermitianMatrix n) : ℝ :=
  ((T.val * X.val).trace).re

/-- The Hermitian continuous dual. -/
abbrev HermitianDual (n : Type u) [Fintype n] [DecidableEq n] :=
  StrongDual ℝ (HermitianMatrix n)

namespace HermitianMatrix

/-- The inherited real Hilbert inner product is the trace pairing. -/
theorem inner_eq_tracePairing (T X : HermitianMatrix n) :
    inner ℝ T X = tracePairing T X := by
  letI : NormedAddCommGroup (CMatrix n) :=
    Matrix.toMatrixNormedAddCommGroup (1 : CMatrix n) Matrix.PosDef.one
  letI : InnerProductSpace ℂ (CMatrix n) :=
    Matrix.toMatrixInnerProductSpace (1 : CMatrix n) Matrix.PosSemidef.one
  letI : InnerProductSpace ℝ (CMatrix n) :=
    InnerProductSpace.complexToReal
  change re (inner ℂ
    ((toCMatrixLinear : HermitianMatrix n →ₗ[ℝ] CMatrix n) T)
    ((toCMatrixLinear : HermitianMatrix n →ₗ[ℝ] CMatrix n) X)) = _
  change ((X.val * 1 * T.valᴴ).trace).re = ((T.val * X.val).trace).re
  calc
    ((X.val * 1 * T.valᴴ).trace).re = ((X.val * T.val).trace).re := by
      rw [T.isHermitian.eq]
      simp
    _ = ((T.val * X.val).trace).re := by
      rw [Matrix.trace_mul_comm X.val T.val]

/-- The squared Frobenius norm agrees with self trace pairing. -/
theorem norm_sq_eq_tracePairing_self (X : HermitianMatrix n) :
    ‖X‖ ^ 2 = tracePairing X X := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ)]
  exact inner_eq_tracePairing X X

end HermitianMatrix

export HermitianMatrix (inner_eq_tracePairing norm_sq_eq_tracePairing_self)

/-- The trace-pairing functional represented by `T`. -/
noncomputable def tracePairingCLM (T : HermitianMatrix n) : HermitianDual n :=
  (InnerProductSpace.toDual ℝ (HermitianMatrix n)) T

@[simp]
theorem tracePairingCLM_apply (T X : HermitianMatrix n) :
    tracePairingCLM T X = tracePairing T X := by
  rw [tracePairingCLM, InnerProductSpace.toDual_apply_apply, inner_eq_tracePairing]





/-- Hermitian matrices included continuously into ambient complex matrices. -/
noncomputable def hermitianInclusion : HermitianMatrix n →L[ℝ] CMatrix n :=
  LinearMap.toContinuousLinearMap
    (HermitianMatrix.toCMatrixLinear : HermitianMatrix n →ₗ[ℝ] CMatrix n)



/-- The Hermitian projection `(A + Aᴴ) / 2` as a real-linear map. -/
def hermitianProjectionLinear : CMatrix n →ₗ[ℝ] HermitianMatrix n where
  toFun A :=
    ⟨(2 : ℝ)⁻¹ • (A + Aᴴ),
      (Matrix.isHermitian_add_transpose_self A).smul (IsSelfAdjoint.all ((2 : ℝ)⁻¹))⟩
  map_add' A B := by
    ext i j
    simp [Matrix.conjTranspose_add, add_assoc, add_left_comm]
  map_smul' c A := by
    ext i j
    simp [Matrix.conjTranspose_smul, mul_comm, mul_left_comm, mul_assoc]

/-- The continuous Hermitian projection `(A + Aᴴ) / 2`. -/
noncomputable def hermitianProjection : CMatrix n →L[ℝ] HermitianMatrix n :=
  LinearMap.toContinuousLinearMap
    (hermitianProjectionLinear : CMatrix n →ₗ[ℝ] HermitianMatrix n)

@[simp]
theorem hermitianInclusion_apply (X : HermitianMatrix n) :
    hermitianInclusion X = X.val := rfl

@[simp]
theorem hermitianProjection_apply (A : CMatrix n) :
    (hermitianProjection A).val = (2 : ℝ)⁻¹ • (A + Aᴴ) := rfl









end

end QIT


