-- Prove2me | solution 1 for QIT.State.sandwichedRenyiKrausAdjointInputWitness_eq_rotatedKrausAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:32:06.80429+00:00
-- url     : https://prove2.me/submissions/4da8e6a3-7d68-4cdd-a971-5976ef280b43

import Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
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
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

open QIT
open QIT.State

open RenyiDPI.Statement





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness

theorem solution
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (B : CMatrix b) (α : ℝ) :
    sandwichedRenyiKrausAdjointInputWitness σ Φ K B α =
      MatrixMap.krausAdjoint
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix b := CFC.rpow (Φ.applyState σ).matrix s
  let D : CMatrix a := CFC.rpow σ.matrix (-s)
  have hCstar : Matrix.conjTranspose C = C := by
    exact (State.rpowMatrix_posSemidef (Φ.applyState σ) s).isHermitian.eq
  have hDstar : Matrix.conjTranspose D = D := by
    exact (State.rpowMatrix_posSemidef σ (-s)).isHermitian.eq
  have hCstar' :
      Matrix.conjTranspose (CFC.rpow (Φ.applyState σ).matrix s) =
        CFC.rpow (Φ.applyState σ).matrix s := by
    simpa [C] using hCstar
  have hDstar' :
      Matrix.conjTranspose (CFC.rpow σ.matrix (-s)) =
        CFC.rpow σ.matrix (-s) := by
    simpa [D] using hDstar
  have hCstar'' :
      Matrix.conjTranspose (CFC.rpow (Φ.applyState σ).matrix ((1 - α) / (2 * α))) =
        CFC.rpow (Φ.applyState σ).matrix ((1 - α) / (2 * α)) := by
    simpa [s] using hCstar'
  have hDstar'' :
      Matrix.conjTranspose (CFC.rpow σ.matrix (-((1 - α) / (2 * α)))) =
        CFC.rpow σ.matrix (-((1 - α) / (2 * α))) := by
    simpa [s] using hDstar'
  ext i j
  simp only [sandwichedRenyiKrausAdjointInputWitness, sandwichedRenyiRotatedKraus,
    sandwichedRenyiHolderDualEffect, MatrixMap.krausAdjoint, Matrix.conjTranspose_mul]
  rw [hCstar'', hDstar'']
  simp [Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul]
