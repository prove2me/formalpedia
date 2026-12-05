-- Prove2me | Definitions.hex_05.hex_59.Def_QIT_Information_AlickiFannesWinter
-- name    : QIT_Information_AlickiFannesWinter
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:09:41.541229+00:00
-- url     : https://prove2.me/theorems/0559e4b2-4f70-5c30-9504-7b4a69fdd50c
-- title:
--   Alicki--Fannes--Winter continuity
-- statement:
--   This module contains the scalar entropy terms and finite-dimensional
--   conditional-entropy continuity theorem used by the
--   Alicki--Fannes--Winter bound.  The public theorem is source-shaped around the
--   normalized trace distance `1/2 ‖ρ - σ‖₁` and the modulus
--   `2 ε log₂ |A| + (1 + ε) h₂(ε / (1 + ε))`.
--
--   Binary entropy in bits, with the repository's `0 log 0 = 0` convention. Binary convex mixture `(1 - p)ρ + pτ` of two states.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/AlickiFannesWinter.lean

import Definitions.hex_ee.hex_44.Def_QIT_Information_Entropy_ConditionalEntropyConcavity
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
# Alicki--Fannes--Winter continuity

This module contains the scalar entropy terms and finite-dimensional
conditional-entropy continuity theorem used by the
Alicki--Fannes--Winter bound.  The public theorem is source-shaped around the
normalized trace distance `1/2 ‖ρ - σ‖₁` and the modulus
`2 ε log₂ |A| + (1 + ε) h₂(ε / (1 + ε))`.
-/


namespace QIT

open Filter
open scoped ComplexOrder MatrixOrder NNReal

universe u v

noncomputable section

/-- Binary entropy in bits, with the repository's `0 log 0 = 0` convention. -/
def binaryEntropy (ε : ℝ) : ℝ :=
  -xlog2 ε - xlog2 (1 - ε)

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]























/-- Binary convex mixture `(1 - p)ρ + pτ` of two states. -/
def binaryMix (p : ℝ) (ρ τ : State a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : State a where
  matrix := (Real.toNNReal (1 - p)) • ρ.matrix + (Real.toNNReal p) • τ.matrix
  pos := by
    exact Matrix.PosSemidef.add
      (ρ.pos.smul (NNReal.coe_nonneg _))
      (τ.pos.smul (NNReal.coe_nonneg _))
  trace_eq_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      ρ.trace_eq_one, τ.trace_eq_one]
    rw [NNReal.smul_def, NNReal.smul_def]
    simp [Algebra.smul_def, Real.toNNReal_of_nonneg hp0,
      Real.toNNReal_of_nonneg (sub_nonneg.mpr hp1)]

@[simp]
theorem binaryMix_matrix (p : ℝ) (ρ τ : State a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binaryMix p ρ τ hp0 hp1).matrix =
      (Real.toNNReal (1 - p)) • ρ.matrix + (Real.toNNReal p) • τ.matrix :=
  rfl











end State



@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, xlog2, log2_one]

@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy, xlog2, log2_one]



































namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]









end State

end

end QIT


