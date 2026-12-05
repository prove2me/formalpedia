-- Prove2me | solution 1 for QIT.audenaertRpowIntegrand_kronecker_inv_mul_right_eq_ando
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:38:14.573997+00:00
-- url     : https://prove2.me/submissions/0a7352e3-36f8-4659-beff-3e6412e6955c

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_48.hex_b3.Thm_QIT_audenaertRpowIntegrand_eq_resolvent
import Theorems.hex_19.hex_10.Thm_QIT_cMatrix_shiftedKroneckerInv_inv_eq_ref_mul_andoDenom_inv

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Frank--Lieb scalar and operator support

Low-level scalar, matrix, integral, and operator inequality support for the
Frank--Lieb sandwiched Renyi route.
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

universe u v w

namespace Matrix

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





end

end Matrix

namespace QIT

noncomputable section

open MeasureTheory

variable {a : Type u} [Fintype a] [DecidableEq a]









/-- Right-multiplying `A ⊗ B⁻¹` by `I ⊗ B` recovers `A ⊗ I`. -/
public theorem cMatrix_kronecker_inv_ref_mul_right
    {b : Type v} [Fintype b] [DecidableEq b]
    {A : CMatrix a} {B : CMatrix b} (hB : B.PosDef) :
    Matrix.kronecker A B⁻¹ * Matrix.kronecker (1 : CMatrix a) B =
      Matrix.kronecker A (1 : CMatrix b) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  calc
    Matrix.kronecker A B⁻¹ * Matrix.kronecker (1 : CMatrix a) B =
      Matrix.kronecker (A * (1 : CMatrix a)) (B⁻¹ * B) := by
        simpa [Matrix.kronecker] using
          (Matrix.mul_kronecker_mul A (1 : CMatrix a) B⁻¹ B).symm
    _ = Matrix.kronecker A (1 : CMatrix b) := by
        rw [Matrix.nonsing_inv_mul B hdet]
        simp



























































end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Frank--Lieb scalar and operator support

Low-level scalar, matrix, integral, and operator inequality support for the
Frank--Lieb sandwiched Renyi route.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator



namespace Matrix

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





end

end Matrix

open QIT



open MeasureTheory

variable {a : Type u} [Fintype a] [DecidableEq a]

public theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    {p r : ℝ} {A : CMatrix a} {B : CMatrix b}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hA : A.PosSemidef) (hB : B.PosDef) :
    audenaertRpowIntegrand p r (Matrix.kronecker A B⁻¹) *
        Matrix.kronecker (1 : CMatrix a) B =
      (r ^ (p - 1)) • Matrix.andoResolventIntegrand (a := a) (b := b) r A B := by
  let C : CMatrix (a × b) := Matrix.kronecker A B⁻¹
  let X : CMatrix (a × b) := Matrix.kronecker A (1 : CMatrix b)
  let Y : CMatrix (a × b) := Matrix.kronecker (1 : CMatrix a) B
  let D : CMatrix (a × b) := X + r • Y
  have hCpsd : C.PosSemidef := by
    simpa [C] using hA.kronecker hB.inv.posSemidef
  have hCmulY : C * Y = X := by
    simpa [C, Y, X] using
      cMatrix_kronecker_inv_ref_mul_right
        (a := a) (b := b) (A := A) (B := B) hB
  have hinv : (C + r • (1 : CMatrix (a × b)))⁻¹ = Y * D⁻¹ := by
    simpa [C, X, Y, D] using
      cMatrix_shiftedKroneckerInv_inv_eq_ref_mul_andoDenom_inv
        (a := a) (b := b) (A := A) (B := B) (r := r) hA hB hr
  calc
    audenaertRpowIntegrand p r (Matrix.kronecker A B⁻¹) *
        Matrix.kronecker (1 : CMatrix a) B =
      (r ^ (p - 1) • (C * (C + r • (1 : CMatrix (a × b)))⁻¹)) * Y := by
        rw [audenaertRpowIntegrand_eq_resolvent hp hr hCpsd]
        simp [audenaertResolventIntegrand, C, Y]
    _ = r ^ (p - 1) • (C * (C + r • (1 : CMatrix (a × b)))⁻¹ * Y) := by
        simp
    _ = r ^ (p - 1) • (C * (Y * D⁻¹) * Y) := by
        rw [hinv]
    _ = r ^ (p - 1) • ((C * Y) * D⁻¹ * Y) := by
        congr 1
        rw [← Matrix.mul_assoc C Y D⁻¹, Matrix.mul_assoc]
    _ = r ^ (p - 1) • (X * D⁻¹ * Y) := by
        rw [hCmulY]
    _ = (r ^ (p - 1)) • Matrix.andoResolventIntegrand (a := a) (b := b) r A B := by
        simp [Matrix.andoResolventIntegrand, X, Y, D]
