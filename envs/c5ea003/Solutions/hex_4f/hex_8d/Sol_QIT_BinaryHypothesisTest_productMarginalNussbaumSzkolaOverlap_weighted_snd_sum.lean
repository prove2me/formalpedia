-- Prove2me | solution 1 for QIT.BinaryHypothesisTest.productMarginalNussbaumSzkolaOverlap_weighted_snd_sum
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:30:40.161632+00:00
-- url     : https://prove2.me/submissions/0b104e07-acf4-4d1a-b421-dbbf4d2c6aa3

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
import Theorems.hex_c7.hex_2e.Thm_QIT_BinaryHypothesisTest_productMarginalNussbaumSzkolaOverlap_weighted_col_sum_eq_productBasis_diag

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
    (rhoAB : State (Prod a b)) (j : b) :
    ∑ x : Prod a b, ∑ i : a,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ) =
      ((stateSpectralWeight rhoAB.marginalB j : NNReal) : ℝ) := by
  classical
  let UA : Matrix.unitaryGroup a ℂ :=
    rhoAB.marginalA.pos.isHermitian.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ :=
    rhoAB.marginalB.pos.isHermitian.eigenvectorUnitary
  let Uprod : Matrix.unitaryGroup (Prod a b) ℂ :=
    productMarginalEigenvectorUnitary rhoAB
  let M : CMatrix (Prod a b) :=
    star (Uprod : CMatrix (Prod a b)) * rhoAB.matrix * (Uprod : CMatrix (Prod a b))
  have hdiag_sum :
      ∑ i : a, (M (i, j) (i, j)).re =
        ((stateSpectralWeight rhoAB.marginalB j : NNReal) : ℝ) := by
    have hpt :=
      partialTraceA_local_unitary_conj (a := a) (b := b)
        rhoAB.matrix UA UB
    have hUprod :
        (Uprod : CMatrix (Prod a b)) =
          Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b) := by
      rfl
    have hptM :
        partialTraceA (a := a) (b := b) M =
          star (UB : CMatrix b) * rhoAB.marginalB.matrix * (UB : CMatrix b) := by
      simpa [M, Uprod, hUprod, State.marginalB_matrix] using hpt
    have hdiag :
        star (UB : CMatrix b) * rhoAB.marginalB.matrix * (UB : CMatrix b) =
          Matrix.diagonal
            (fun k : b => (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) := by
      have hspec := rhoAB.marginalB.pos.isHermitian.spectral_theorem
      have hρB :
          rhoAB.marginalB.matrix =
            (UB : CMatrix b) *
              Matrix.diagonal
                (fun k : b =>
                  (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) *
              star (UB : CMatrix b) := by
        simpa [UB, stateSpectralWeight, Function.comp_def,
          Unitary.conjStarAlgAut_apply] using hspec
      calc
        star (UB : CMatrix b) * rhoAB.marginalB.matrix * (UB : CMatrix b)
            = star (UB : CMatrix b) *
                ((UB : CMatrix b) *
                  Matrix.diagonal
                    (fun k : b =>
                      (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) *
                  star (UB : CMatrix b)) *
                (UB : CMatrix b) := by
                  rw [hρB]
        _ = (star (UB : CMatrix b) * (UB : CMatrix b)) *
              Matrix.diagonal
                (fun k : b =>
                  (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) *
              (star (UB : CMatrix b) * (UB : CMatrix b)) := by
                noncomm_ring
        _ = Matrix.diagonal
              (fun k : b =>
                (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) := by
              rw [Unitary.coe_star_mul_self]
              simp
    have hentry :
        (partialTraceA (a := a) (b := b) M) j j =
          (Matrix.diagonal
            (fun k : b => (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ))
              : CMatrix b) j j := by
      rw [hptM, hdiag]
    have hre := congrArg Complex.re hentry
    simpa [partialTraceA, Matrix.diagonal, M] using hre
  calc
    ∑ x : Prod a b, ∑ i : a,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ)
        =
      ∑ i : a, ∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ) := by
        rw [Finset.sum_comm]
    _ = ∑ i : a, (M (i, j) (i, j)).re := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        exact productMarginalNussbaumSzkolaOverlap_weighted_col_sum_eq_productBasis_diag
          rhoAB (i, j)
    _ = ((stateSpectralWeight rhoAB.marginalB j : NNReal) : ℝ) := hdiag_sum
