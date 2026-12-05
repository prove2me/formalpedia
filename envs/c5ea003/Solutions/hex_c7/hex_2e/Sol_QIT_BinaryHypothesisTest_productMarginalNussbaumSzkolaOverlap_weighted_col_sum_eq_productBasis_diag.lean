-- Prove2me | solution 1 for QIT.BinaryHypothesisTest.productMarginalNussbaumSzkolaOverlap_weighted_col_sum_eq_productBasis_diag
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:30:12.448026+00:00
-- url     : https://prove2.me/submissions/57de9c9e-814c-4400-8ff5-e9cc9a5739b9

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
    (rhoAB : State (Prod a b)) (y : Prod a b) :
    ∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) =
      ((star (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)) *
        rhoAB.matrix * (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)))
          y y).re := by
  classical
  let Urho : Matrix.unitaryGroup (Prod a b) ℂ :=
    rhoAB.pos.isHermitian.eigenvectorUnitary
  let Uprod : Matrix.unitaryGroup (Prod a b) ℂ :=
    productMarginalEigenvectorUnitary rhoAB
  let D : CMatrix (Prod a b) :=
    Matrix.diagonal
      (fun x : Prod a b => (((stateSpectralWeight rhoAB x : NNReal) : ℝ) : ℂ))
  let T : CMatrix (Prod a b) :=
    star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))
  have hrho :
      rhoAB.matrix = (Urho : CMatrix (Prod a b)) * D * star (Urho : CMatrix (Prod a b)) := by
    simpa [Urho, D, stateSpectralWeight, Function.comp_def,
      Unitary.conjStarAlgAut_apply]
      using rhoAB.pos.isHermitian.spectral_theorem
  have hmatrix :
      star (Uprod : CMatrix (Prod a b)) * rhoAB.matrix *
          (Uprod : CMatrix (Prod a b)) =
        star T * D * T := by
    rw [hrho]
    dsimp [T]
    calc
      star (Uprod : CMatrix (Prod a b)) *
          ((Urho : CMatrix (Prod a b)) * D * star (Urho : CMatrix (Prod a b))) *
          (Uprod : CMatrix (Prod a b))
          =
        (star (Uprod : CMatrix (Prod a b)) * (Urho : CMatrix (Prod a b))) *
          D * (star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))) := by
            noncomm_ring
      _ = star (star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))) *
          D * (star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))) := by
            simp [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  have hentry := congrFun (congrFun hmatrix y) y
  have hre := congrArg Complex.re hentry
  have hdiag :
      ((star T * D * T) y y).re =
        ∑ x : Prod a b,
          ((stateSpectralWeight rhoAB x : NNReal) : ℝ) * Complex.normSq (T x y) := by
    simp [D, Matrix.mul_apply, Matrix.diagonal,
      Matrix.star_eq_conjTranspose, Complex.normSq_apply,
      mul_left_comm, mul_comm]
  change
    ∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) =
      ((star (Uprod : CMatrix (Prod a b)) * rhoAB.matrix *
        (Uprod : CMatrix (Prod a b))) y y).re
  rw [hre]
  rw [hdiag]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  have hoverlap :
      ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) =
        Complex.normSq (T x y) := by
    change Complex.normSq
        ((productMarginalNussbaumSzkolaTransitionUnitary rhoAB : CMatrix (Prod a b)) x y) =
      Complex.normSq (T x y)
    congr 1
  rw [hoverlap]
