-- Prove2me | solution 1 for QIT.traceNorm_variational_contraction_abs_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:44:59.724171+00:00
-- url     : https://prove2.me/submissions/f9d66b57-64f0-4aea-b6bf-487e39fb908b

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic
import Theorems.hex_75.hex_d6.Thm_QIT_ReferenceIsometry_exists_eq_mul_transpose_of_mul_conjTranspose_eq
import Theorems.hex_bb.hex_29.Thm_QIT_posSemidef_trace_mul_contraction_abs_le_trace_re

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Trace-norm variational witness

This module proves the finite-dimensional trace-norm variational route:
existence of an attaining matrix unitary, the universal upper bound for every
matrix unitary, and the `ReferenceUnitary` squared repackaging used downstream
by the Uhlmann leaf.
-/


open scoped ComplexOrder MatrixOrder

open Matrix

namespace Complex



end Complex

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]



private theorem transpose_referenceIsometry_matrix_mem_unitary
    (V : ReferenceIsometry a a) :
    Matrix.transpose V.matrix ∈ Matrix.unitaryGroup a ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have h := congrFun (congrFun V.isometry j) i
  simpa [Matrix.mul_apply, Matrix.conjTranspose, Matrix.transpose, Matrix.one_apply,
    Finset.mul_sum, mul_comm, eq_comm] using h





















































namespace State



end State























namespace ReferenceIsometry

universe w

variable {b : Type v} [Fintype b] [DecidableEq b]






end ReferenceIsometry







end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Trace-norm variational witness

This module proves the finite-dimensional trace-norm variational route:
existence of an attaining matrix unitary, the universal upper bound for every
matrix unitary, and the `ReferenceUnitary` squared repackaging used downstream
by the Uhlmann leaf.
-/



open scoped ComplexOrder MatrixOrder

open Matrix

namespace Complex



end Complex

open QIT

universe u v



variable {a : Type u} [Fintype a] [DecidableEq a]

theorem solution
    (M K : CMatrix a) (hK : Kᴴ * K ≤ 1) :
    Complex.abs ((M * K).trace) ≤ traceNorm M := by
  classical
  let P : CMatrix a := psdSqrt (Mᴴ * M)
  have hP_hm : P.IsHermitian := psdSqrt_isHermitian (Mᴴ * M)
  have hP_sq : P * P = Mᴴ * M :=
    psdSqrt_mul_self_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self M)
  have hGram : P * Pᴴ = Mᴴ * (Mᴴ)ᴴ := by
    rw [hP_hm.eq, hP_sq, Matrix.conjTranspose_conjTranspose]
  obtain ⟨V, hV⟩ :=
    ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
      (A := P) (B := Mᴴ) hGram (Nat.le_refl _)
  let W : Matrix.unitaryGroup a ℂ :=
    ⟨Matrix.transpose V.matrix, transpose_referenceIsometry_matrix_mem_unitary V⟩
  have hM : M = (W : CMatrix a)ᴴ * P := by
    have h := congrArg Matrix.conjTranspose hV
    simpa [W, hP_hm.eq, Matrix.conjTranspose_mul] using h
  let Z : CMatrix a := K * (W : CMatrix a)ᴴ
  have hZ : Zᴴ * Z ≤ 1 := by
    have hZeq : Zᴴ * Z = (W : CMatrix a) * (Kᴴ * K) * (W : CMatrix a)ᴴ := by
      simp [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hZeq]
    calc
      (W : CMatrix a) * (Kᴴ * K) * (W : CMatrix a)ᴴ ≤
          (W : CMatrix a) * (1 : CMatrix a) * (W : CMatrix a)ᴴ := by
            have hnon : 0 ≤ (1 : CMatrix a) - Kᴴ * K := sub_nonneg.mpr hK
            have hconj : 0 ≤
                (W : CMatrix a) * ((1 : CMatrix a) - Kᴴ * K) * (W : CMatrix a)ᴴ :=
              by
                have h :=
                  (Matrix.nonneg_iff_posSemidef.mp hnon).conjTranspose_mul_mul_same
                    ((W : CMatrix a)ᴴ)
                simpa [Matrix.conjTranspose_conjTranspose] using
                  (Matrix.nonneg_iff_posSemidef.mpr h)
            have hdiff :
                (W : CMatrix a) * ((1 : CMatrix a) - Kᴴ * K) * (W : CMatrix a)ᴴ =
                  ((W : CMatrix a) * (1 : CMatrix a) * (W : CMatrix a)ᴴ) -
                    ((W : CMatrix a) * (Kᴴ * K) * (W : CMatrix a)ᴴ) := by
              noncomm_ring
            exact sub_nonneg.mp (by simpa [hdiff] using hconj)
      _ = 1 := by
            rw [Matrix.mul_one]
            change (W : CMatrix a) * star (W : CMatrix a) = 1
            exact (Matrix.mem_unitaryGroup_iff.mp W.2)
  have htrace : (M * K).trace = (P * Z).trace := by
    calc
      (M * K).trace = ((W : CMatrix a)ᴴ * P * K).trace := by
        simp [hM, Matrix.mul_assoc]
      _ = ((W : CMatrix a)ᴴ * (P * K)).trace := by
        exact congrArg Matrix.trace
          (Matrix.mul_assoc ((W : CMatrix a)ᴴ) P K)
      _ = ((P * K) * (W : CMatrix a)ᴴ).trace := by
        exact Matrix.trace_mul_comm ((W : CMatrix a)ᴴ) (P * K)
      _ = (P * (K * (W : CMatrix a)ᴴ)).trace := by
        simp [Matrix.mul_assoc]
      _ = (P * Z).trace := rfl
  calc
    Complex.abs ((M * K).trace) = Complex.abs ((P * Z).trace) := by rw [htrace]
    _ ≤ P.trace.re :=
          posSemidef_trace_mul_contraction_abs_le_trace_re P
            (psdSqrt_pos (Mᴴ * M)) Z hZ
    _ = traceNorm M := by rfl
