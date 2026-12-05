-- Prove2me | solution 1 for QIT.Matrix.trace_mul_unitary_conj_diagonal_right_re
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:30:19.839835+00:00
-- url     : https://prove2.me/submissions/8f05037b-806a-494b-a289-8a531d31fd91

import Definitions.hex_b9.hex_66.Def_QIT_Information_Entropy_MutualInformationDPI
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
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
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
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
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/








/-!
# Mutual information data processing

This module develops the local-channel rewrite layer needed for the
Khatri--Wilde quantum mutual information data-processing statement
[KhatriWilde2024Principles, Chapters/entropies.tex:1081-1130].
-/



open scoped ComplexOrder MatrixOrder

open QIT

universe u v w x y z



open QIT
open QIT.Matrix

variable {α : Type u} [Fintype α] [DecidableEq α]

theorem solution
    (U : Matrix.unitaryGroup α ℂ) (B : CMatrix α) (e : α → ℝ) :
    ((B * ((U : CMatrix α) * (Matrix.diagonal fun i => ((e i : ℝ) : ℂ)) *
      star (U : CMatrix α))).trace).re =
      ∑ i : α, ((star (U : CMatrix α) * B * (U : CMatrix α)) i i).re * e i := by
  let D : CMatrix α := Matrix.diagonal fun i => ((e i : ℝ) : ℂ)
  have htrace :
      (B * ((U : CMatrix α) * D * star (U : CMatrix α))).trace =
        ((star (U : CMatrix α) * B * (U : CMatrix α)) * D).trace := by
    calc
      (B * ((U : CMatrix α) * D * star (U : CMatrix α))).trace =
          (((B * (U : CMatrix α)) * D) * star (U : CMatrix α)).trace := by
            simp [Matrix.mul_assoc]
      _ = (star (U : CMatrix α) * ((B * (U : CMatrix α)) * D)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = ((star (U : CMatrix α) * B * (U : CMatrix α)) * D).trace := by
            simp [Matrix.mul_assoc]
  rw [htrace]
  simp [D, Matrix.trace, Matrix.diagonal, Matrix.mul_apply, Complex.mul_re]
