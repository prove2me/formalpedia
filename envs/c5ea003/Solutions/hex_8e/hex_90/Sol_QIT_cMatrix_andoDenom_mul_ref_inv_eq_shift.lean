-- Prove2me | solution 1 for QIT.cMatrix_andoDenom_mul_ref_inv_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:34:41.932135+00:00
-- url     : https://prove2.me/submissions/bf13dd9f-96f0-48f6-83d2-afa28c06e200

import Definitions.hex_8c.hex_4b.Def_QIT_Information_Renyi_RenyiDPI_Domain
import Definitions.hex_38.hex_5f.Def_QIT_States_TraceNorm_Audenaert
import Definitions.hex_51.hex_a6.Def_QIT_Util_CMatrixCLM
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
    {A : CMatrix a} {B : CMatrix b} (hB : B.PosDef) {r : ℝ} :
    (Matrix.kronecker A (1 : CMatrix b) +
        r • Matrix.kronecker (1 : CMatrix a) B) *
      Matrix.kronecker (1 : CMatrix a) B⁻¹ =
    Matrix.kronecker A B⁻¹ + r • (1 : CMatrix (a × b)) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  calc
    (Matrix.kronecker A (1 : CMatrix b) +
        r • Matrix.kronecker (1 : CMatrix a) B) *
      Matrix.kronecker (1 : CMatrix a) B⁻¹ =
      Matrix.kronecker A (1 : CMatrix b) *
          Matrix.kronecker (1 : CMatrix a) B⁻¹ +
        (r • Matrix.kronecker (1 : CMatrix a) B) *
          Matrix.kronecker (1 : CMatrix a) B⁻¹ := by
        rw [add_mul]
    _ = Matrix.kronecker A B⁻¹ + r • (1 : CMatrix (a × b)) := by
        have h₁ :
            Matrix.kronecker A (1 : CMatrix b) *
                Matrix.kronecker (1 : CMatrix a) B⁻¹ =
              Matrix.kronecker A B⁻¹ := by
          calc
            Matrix.kronecker A (1 : CMatrix b) *
                Matrix.kronecker (1 : CMatrix a) B⁻¹ =
              Matrix.kronecker (A * (1 : CMatrix a))
                ((1 : CMatrix b) * B⁻¹) := by
                simpa [Matrix.kronecker] using
                  (Matrix.mul_kronecker_mul
                    A (1 : CMatrix a) (1 : CMatrix b) B⁻¹).symm
            _ = Matrix.kronecker A B⁻¹ := by
                simp
        have h₂ :
            (r • Matrix.kronecker (1 : CMatrix a) B) *
                Matrix.kronecker (1 : CMatrix a) B⁻¹ =
              r • (1 : CMatrix (a × b)) := by
          calc
            (r • Matrix.kronecker (1 : CMatrix a) B) *
                Matrix.kronecker (1 : CMatrix a) B⁻¹ =
              r •
                (Matrix.kronecker (1 : CMatrix a) B *
                  Matrix.kronecker (1 : CMatrix a) B⁻¹) := by
                simp
            _ = r • (1 : CMatrix (a × b)) := by
                have hmul :
                    Matrix.kronecker (1 : CMatrix a) B *
                        Matrix.kronecker (1 : CMatrix a) B⁻¹ =
                      1 := by
                  calc
                    Matrix.kronecker (1 : CMatrix a) B *
                        Matrix.kronecker (1 : CMatrix a) B⁻¹ =
                      Matrix.kronecker
                        ((1 : CMatrix a) * (1 : CMatrix a)) (B * B⁻¹) := by
                        simpa [Matrix.kronecker] using
                          (Matrix.mul_kronecker_mul
                            (1 : CMatrix a) (1 : CMatrix a) B B⁻¹).symm
                    _ = 1 := by
                        rw [Matrix.mul_nonsing_inv B hdet]
                        simp
                rw [hmul]
        rw [h₁, h₂]
