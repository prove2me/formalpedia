-- Prove2me | solution 1 for QIT.posSemidef_trace_mul_unitary_abs_le_trace_re
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:42:39.249538+00:00
-- url     : https://prove2.me/submissions/55959db7-efa2-4759-9e0f-0cb77b8970b5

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





private theorem trace_diagonal_mul_eq_sum (d : a → ℂ) (U : CMatrix a) :
    (Matrix.diagonal d * U).trace = ∑ i, d i * U i i := by
  simp [Matrix.trace, Matrix.diagonal_mul]



















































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
    (P : CMatrix a) (hP : P.PosSemidef) (U : Matrix.unitaryGroup a ℂ) :
    Complex.abs ((P * (U : CMatrix a)).trace) ≤ P.trace.re := by
  classical
  let E : Matrix.unitaryGroup a ℂ := hP.1.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal (fun i => ((hP.1.eigenvalues i : ℝ) : ℂ))
  let U' : Matrix.unitaryGroup a ℂ := E⁻¹ * U * E
  have hPdiag : P = (E : CMatrix a) * D * (E⁻¹ : Matrix.unitaryGroup a ℂ) := by
    simpa [E, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hP.1.spectral_theorem
  have htrace :
      (P * (U : CMatrix a)).trace = (D * (U' : CMatrix a)).trace := by
    calc
      (P * (U : CMatrix a)).trace =
          (((E : CMatrix a) * D * (E⁻¹ : Matrix.unitaryGroup a ℂ)) * U).trace := by
            simp [hPdiag]
      _ = ((E : CMatrix a) * D * ((E⁻¹ : Matrix.unitaryGroup a ℂ) * U)).trace := by
            simp [Matrix.mul_assoc]
      _ = (((E⁻¹ : Matrix.unitaryGroup a ℂ) * U) * (E : CMatrix a) * D).trace := by
            rw [Matrix.trace_mul_cycle]
      _ = (D * (U' : CMatrix a)).trace := by
            rw [Matrix.trace_mul_comm]
            simp [U', Matrix.mul_assoc]
  have hdiag :
      (D * (U' : CMatrix a)).trace =
        ∑ i, ((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i := by
    simpa [D] using trace_diagonal_mul_eq_sum
      (fun i => ((hP.1.eigenvalues i : ℝ) : ℂ)) (U' : CMatrix a)
  have hsum_abs :
      Complex.abs ((D * (U' : CMatrix a)).trace) ≤
        ∑ i, ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖ := by
    rw [hdiag]
    simpa [Complex.abs] using
      (norm_sum_le (s := Finset.univ)
        (f := fun i => ((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i))
  have hterm :
      (fun i => ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖) ≤
        fun i => hP.1.eigenvalues i := by
    intro i
    have hlambda : 0 ≤ hP.1.eigenvalues i := hP.eigenvalues_nonneg i
    have hentry : ‖(U' : CMatrix a) i i‖ ≤ (1 : ℝ) :=
      entry_norm_bound_of_unitary (show (U' : CMatrix a) ∈ Matrix.unitaryGroup a ℂ from U'.2) i i
    calc
      ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖ =
          hP.1.eigenvalues i * ‖(U' : CMatrix a) i i‖ := by
            simp [abs_of_nonneg hlambda]
      _ ≤ hP.1.eigenvalues i * 1 :=
            mul_le_mul_of_nonneg_left hentry hlambda
      _ = hP.1.eigenvalues i := by simp
  have hsum_le : (∑ i, ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖) ≤
      ∑ i, hP.1.eigenvalues i := by
    exact Finset.sum_le_sum fun i _ => hterm i
  have htrace_sum : P.trace.re = ∑ i, hP.1.eigenvalues i := by
    have h := hP.1.trace_eq_sum_eigenvalues
    exact (congrArg Complex.re h).trans (by simp)
  calc
    Complex.abs ((P * (U : CMatrix a)).trace) =
        Complex.abs ((D * (U' : CMatrix a)).trace) := by rw [htrace]
    _ ≤ ∑ i, ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖ := hsum_abs
    _ ≤ ∑ i, hP.1.eigenvalues i := hsum_le
    _ = P.trace.re := htrace_sum.symm
