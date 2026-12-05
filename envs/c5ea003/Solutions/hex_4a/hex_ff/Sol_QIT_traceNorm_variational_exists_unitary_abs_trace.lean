-- Prove2me | solution 1 for QIT.traceNorm_variational_exists_unitary_abs_trace
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:44:59.523626+00:00
-- url     : https://prove2.me/submissions/dcc1d592-776a-4fa8-bbca-1294bc85ee93

import Definitions.hex_6f.hex_d6.Def_QIT_States_TraceNorm_Variational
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

theorem solution (M : CMatrix a) :
    ∃ U : Matrix.unitaryGroup a ℂ,
      Complex.abs ((M * (U : Matrix a a ℂ)).trace) = traceNorm M := by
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
  let W : Matrix a a ℂ := Matrix.transpose V.matrix
  have hW_unit : W ∈ Matrix.unitaryGroup a ℂ := by
    simpa [W] using transpose_referenceIsometry_matrix_mem_unitary V
  refine ⟨⟨W, hW_unit⟩, ?_⟩
  have hM : M = Wᴴ * P := by
    have h := congrArg Matrix.conjTranspose hV
    simpa [W, hP_hm.eq, Matrix.conjTranspose_mul] using h
  have htrace : (M * W).trace = P.trace := by
    calc
      (M * W).trace = (Wᴴ * P * W).trace := by simp [hM, Matrix.mul_assoc]
      _ = (W * Wᴴ * P).trace := by
        rw [Matrix.trace_mul_cycle]
      _ = P.trace := by
        change ((W * star W) * P).trace = P.trace
        rw [(Matrix.mem_unitaryGroup_iff.mp hW_unit)]
        simp
  have hP_trace_nonneg : 0 ≤ P.trace :=
    Matrix.PosSemidef.trace_nonneg (psdSqrt_pos (Mᴴ * M))
  calc
    Complex.abs ((M * W).trace) = Complex.abs P.trace := by rw [htrace]
    _ = traceNorm M := by
      have hnorm : Complex.abs P.trace = P.trace.re := by
        have hcoe := Complex.eq_coe_norm_of_nonneg hP_trace_nonneg
        have hre : P.trace.re = ‖P.trace‖ := by
          exact (congrArg Complex.re hcoe).trans (by simp)
        exact hre.symm
      simpa [P, traceNorm] using hnorm
