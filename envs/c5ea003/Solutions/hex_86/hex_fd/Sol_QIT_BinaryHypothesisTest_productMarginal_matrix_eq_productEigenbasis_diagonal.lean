-- Prove2me | solution 1 for QIT.BinaryHypothesisTest.productMarginal_matrix_eq_productEigenbasis_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:21.848731+00:00
-- url     : https://prove2.me/submissions/1f87c742-148e-41c0-ae37-38bc4e748608

import Definitions.hex_a0.hex_33.Def_QIT_Information_BinaryHypothesisTest_Spectral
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
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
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
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/












/-!
# Binary hypothesis test spectral API: Nussbaum-Szkola bridge

This module contains the spectral weight of a quantum state and the
Nussbaum-Szkola construction that reduces the quantum Chernoff coefficient to
its classical counterpart.  The API lives at information layer L2 because its
consumers (RenyiLimit and MutualInformationDPI) are L2, while QIT/Classical is
reserved for classical-state infrastructure.  These declarations were relocated
from QIT/HypothesisTesting/ChernoffSupport.lean as part of the L3-to-L2 layering cleanup.
-/



open QIT

universe u v



open scoped ComplexOrder MatrixOrder NNReal ENNReal Topology
open Filter Matrix Polynomial

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

open QIT
open QIT.BinaryHypothesisTest

theorem solution
    (rhoAB : State (Prod a b)) :
    (rhoAB.marginalA.prod rhoAB.marginalB).matrix =
      (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)) *
        Matrix.diagonal
          (fun y : Prod a b =>
            (((productMarginalSpectralWeight rhoAB y : NNReal) : ℝ) : ℂ)) *
        star (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)) := by
  classical
  let UA : Matrix.unitaryGroup a ℂ :=
    rhoAB.marginalA.pos.isHermitian.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ :=
    rhoAB.marginalB.pos.isHermitian.eigenvectorUnitary
  have hA :
      rhoAB.marginalA.matrix =
        (UA : CMatrix a) *
          Matrix.diagonal
            (fun x : a => (((stateSpectralWeight rhoAB.marginalA x : NNReal) : ℝ) : ℂ)) *
          star (UA : CMatrix a) := by
    simpa [UA, stateSpectralWeight, Function.comp_def,
      Unitary.conjStarAlgAut_apply]
      using rhoAB.marginalA.pos.isHermitian.spectral_theorem
  have hB :
      rhoAB.marginalB.matrix =
        (UB : CMatrix b) *
          Matrix.diagonal
            (fun y : b => (((stateSpectralWeight rhoAB.marginalB y : NNReal) : ℝ) : ℂ)) *
          star (UB : CMatrix b) := by
    simpa [UB, stateSpectralWeight, Function.comp_def,
      Unitary.conjStarAlgAut_apply]
      using rhoAB.marginalB.pos.isHermitian.spectral_theorem
  change Matrix.kronecker rhoAB.marginalA.matrix rhoAB.marginalB.matrix =
    (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)) *
      Matrix.diagonal
        (fun y : Prod a b =>
          (((productMarginalSpectralWeight rhoAB y : NNReal) : ℝ) : ℂ)) *
      star (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b))
  rw [hA, hB]
  simp [productMarginalEigenvectorUnitary, productMarginalSpectralWeight, UA, UB,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal,
    Matrix.mul_assoc]
