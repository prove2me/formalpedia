-- Prove2me | solution 1 for QIT.cMatrix_shiftedKroneckerInv_inv_eq_ref_mul_andoDenom_inv
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:36:58.658027+00:00
-- url     : https://prove2.me/submissions/9d196033-729b-4a71-bf09-4edb5191f7e4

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
import Theorems.hex_8e.hex_90.Thm_QIT_cMatrix_andoDenom_mul_ref_inv_eq_shift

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

namespace Matrix

universe u v

noncomputable section

variable {α : Type u} {β : Type v}



























































section AndoResolvent

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



/-- The Ando resolvent denominator is positive definite when `A ≥ 0`, `B > 0`,
and `r > 0`. -/
theorem andoDenom_posDef
    {r : ℝ} {A : QIT.CMatrix a} {B : QIT.CMatrix b}
    (hA : A.PosSemidef) (hB : B.PosDef) (hr : 0 < r) :
    (Matrix.kronecker A (1 : QIT.CMatrix b) +
      r • Matrix.kronecker (1 : QIT.CMatrix a) B).PosDef := by
  have hleft :
      (Matrix.kronecker A (1 : QIT.CMatrix b)).PosSemidef :=
    hA.kronecker Matrix.PosSemidef.one
  have hright₀ :
      (Matrix.kronecker (1 : QIT.CMatrix a) B).PosDef :=
    Matrix.PosDef.one.kronecker hB
  have hright :
      (r • Matrix.kronecker (1 : QIT.CMatrix a) B).PosDef :=
    Matrix.PosDef.smul hright₀ hr
  exact Matrix.PosDef.posSemidef_add hleft hright









end AndoResolvent



end

end Matrix

namespace QIT

universe u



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

universe u v w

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
    {r : ℝ} {A : CMatrix a} {B : CMatrix b}
    (hA : A.PosSemidef) (hB : B.PosDef) (hr : 0 < r) :
    (Matrix.kronecker A B⁻¹ + r • (1 : CMatrix (a × b)))⁻¹ =
      Matrix.kronecker (1 : CMatrix a) B *
        (Matrix.kronecker A (1 : CMatrix b) +
          r • Matrix.kronecker (1 : CMatrix a) B)⁻¹ := by
  let X : CMatrix (a × b) := Matrix.kronecker A (1 : CMatrix b)
  let Y : CMatrix (a × b) := Matrix.kronecker (1 : CMatrix a) B
  let C : CMatrix (a × b) := Matrix.kronecker A B⁻¹
  let D : CMatrix (a × b) := X + r • Y
  have hYpd : Y.PosDef := by
    simpa [Y] using Matrix.PosDef.one.kronecker hB
  have hYdet : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hYpd.isUnit
  have hDpd : D.PosDef := by
    simpa [X, Y, D] using Matrix.andoDenom_posDef (a := a) (b := b) hA hB hr
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hDpd.isUnit
  have hYinv : Y⁻¹ = Matrix.kronecker (1 : CMatrix a) B⁻¹ := by
    simpa [Y] using (Matrix.inv_kronecker (1 : CMatrix a) B)
  have hDYinv : D * Y⁻¹ = C + r • (1 : CMatrix (a × b)) := by
    rw [hYinv]
    simpa [X, Y, C, D] using
      cMatrix_andoDenom_mul_ref_inv_eq_shift
        (a := a) (b := b) (A := A) (B := B) (r := r) hB
  apply Matrix.inv_eq_right_inv
  calc
    (C + r • (1 : CMatrix (a × b))) * (Y * D⁻¹) =
        (D * Y⁻¹) * (Y * D⁻¹) := by
      rw [hDYinv]
    _ = D * (Y⁻¹ * (Y * D⁻¹)) := by
      exact Matrix.mul_assoc D Y⁻¹ (Y * D⁻¹)
    _ = D * ((Y⁻¹ * Y) * D⁻¹) := by
      exact congrArg (fun Z : CMatrix (a × b) => D * Z)
        (Matrix.mul_assoc Y⁻¹ Y D⁻¹).symm
    _ = D * (1 * D⁻¹) := by
      rw [Matrix.nonsing_inv_mul Y hYdet]
    _ = 1 := by
      rw [Matrix.one_mul, Matrix.mul_nonsing_inv D hDdet]
