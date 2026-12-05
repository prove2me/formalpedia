-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQInner_mul_sourceWeight_trace_re_eq
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:32:07.00742+00:00
-- url     : https://prove2.me/submissions/ea26e9dc-743a-4498-aceb-4f8a1cc6a0ce

import Definitions.hex_76.hex_8b.Def_QIT_Information_Renyi_FrankLieb_Concavity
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
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    {ρ σ H : CMatrix a} (hσ : σ.PosDef) {α c : ℝ}
    (hc : c = (1 - α) / α) :
    let D : CMatrix a := CFC.rpow σ (-(c / 2))
    (((sandwichedRenyiQInner ρ σ α) * (D * H * D)).trace).re =
      ((ρ * H).trace).re := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ s
  let D : CMatrix a := CFC.rpow σ (-s)
  have hc_half : c / 2 = s := by
    rw [hc]
    ring
  have hD_def : CFC.rpow σ (-(c / 2)) = D := by
    simp [D, s, hc_half]
  have hCD : C * D = 1 := by
    simpa [C, D] using
      (CFC.rpow_mul_rpow_neg (a := σ) s
        (ha := Matrix.PosDef.isStrictlyPositive hσ))
  have hDC : D * C = 1 := by
    simpa [C, D] using
      (CFC.rpow_neg_mul_rpow (a := σ) s
        (ha := Matrix.PosDef.isStrictlyPositive hσ))
  dsimp only
  rw [hD_def]
  change ((((C * ρ * C) * (D * H * D)).trace).re = ((ρ * H).trace).re)
  calc
    (((C * ρ * C) * (D * H * D)).trace).re =
        (((D * H * D) * (C * ρ * C)).trace).re := by
          exact congrArg Complex.re (Matrix.trace_mul_comm (C * ρ * C) (D * H * D))
    _ = (((D * H * ρ) * C).trace).re := by
          have hmat :
              (D * H * D) * (C * ρ * C) = (D * H * ρ) * C := by
            calc
            (D * H * D) * (C * ρ * C) =
                (D * H) * (D * (C * (ρ * C))) := by
                  simp [Matrix.mul_assoc]
            _ = (D * H) * ((D * C) * (ρ * C)) := by
                  rw [← Matrix.mul_assoc D C (ρ * C)]
            _ = (D * H) * (ρ * C) := by
                  rw [hDC, Matrix.one_mul]
            _ = (D * H * ρ) * C := by
                  simp [Matrix.mul_assoc]
          exact congrArg (fun X : CMatrix a => X.trace.re) hmat
    _ = ((C * (D * H * ρ)).trace).re := by
          exact congrArg Complex.re (Matrix.trace_mul_comm (D * H * ρ) C)
    _ = ((H * ρ).trace).re := by
          have hmat : C * (D * H * ρ) = H * ρ := by
            calc
            C * (D * H * ρ) = C * (D * (H * ρ)) := by
              simp [Matrix.mul_assoc]
            _ = (C * D) * (H * ρ) := by
              rw [Matrix.mul_assoc C D (H * ρ)]
            _ = H * ρ := by
              rw [hCD, Matrix.one_mul]
          exact congrArg (fun X : CMatrix a => X.trace.re) hmat
    _ = ((ρ * H).trace).re := by
          exact congrArg Complex.re (Matrix.trace_mul_comm H ρ)
