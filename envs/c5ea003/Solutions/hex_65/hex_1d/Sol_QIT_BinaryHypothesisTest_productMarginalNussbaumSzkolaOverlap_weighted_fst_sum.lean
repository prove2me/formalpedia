-- Prove2me | solution 1 for QIT.BinaryHypothesisTest.productMarginalNussbaumSzkolaOverlap_weighted_fst_sum
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:30:39.918926+00:00
-- url     : https://prove2.me/submissions/07df7496-307b-4fc4-b7fa-078ead2e3b30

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
    (rhoAB : State (Prod a b)) (i : a) :
    ∑ x : Prod a b, ∑ j : b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ) =
      ((stateSpectralWeight rhoAB.marginalA i : NNReal) : ℝ) := by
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
      ∑ j : b, (M (i, j) (i, j)).re =
        ((stateSpectralWeight rhoAB.marginalA i : NNReal) : ℝ) := by
    have hpt :=
      partialTraceB_local_unitary_conj (a := a) (b := b)
        rhoAB.matrix UA UB
    have hUprod :
        (Uprod : CMatrix (Prod a b)) =
          Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b) := by
      rfl
    have hptM :
        partialTraceB (a := a) (b := b) M =
          star (UA : CMatrix a) * rhoAB.marginalA.matrix * (UA : CMatrix a) := by
      simpa [M, Uprod, hUprod, State.marginalA_matrix] using hpt
    have hdiag :
        star (UA : CMatrix a) * rhoAB.marginalA.matrix * (UA : CMatrix a) =
          Matrix.diagonal
            (fun k : a => (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) := by
      have hspec := rhoAB.marginalA.pos.isHermitian.spectral_theorem
      have hρA :
          rhoAB.marginalA.matrix =
            (UA : CMatrix a) *
              Matrix.diagonal
                (fun k : a =>
                  (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) *
              star (UA : CMatrix a) := by
        simpa [UA, stateSpectralWeight, Function.comp_def,
          Unitary.conjStarAlgAut_apply] using hspec
      calc
        star (UA : CMatrix a) * rhoAB.marginalA.matrix * (UA : CMatrix a)
            = star (UA : CMatrix a) *
                ((UA : CMatrix a) *
                  Matrix.diagonal
                    (fun k : a =>
                      (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) *
                  star (UA : CMatrix a)) *
                (UA : CMatrix a) := by
                  rw [hρA]
        _ = (star (UA : CMatrix a) * (UA : CMatrix a)) *
              Matrix.diagonal
                (fun k : a =>
                  (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) *
              (star (UA : CMatrix a) * (UA : CMatrix a)) := by
                noncomm_ring
        _ = Matrix.diagonal
              (fun k : a =>
                (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) := by
              rw [Unitary.coe_star_mul_self]
              simp
    have hentry :
        (partialTraceB (a := a) (b := b) M) i i =
          (Matrix.diagonal
            (fun k : a => (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ))
              : CMatrix a) i i := by
      rw [hptM, hdiag]
    have hre := congrArg Complex.re hentry
    simpa [partialTraceB, Matrix.diagonal, M] using hre
  calc
    ∑ x : Prod a b, ∑ j : b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ)
        =
      ∑ j : b, ∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ) := by
        rw [Finset.sum_comm]
    _ = ∑ j : b, (M (i, j) (i, j)).re := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        exact productMarginalNussbaumSzkolaOverlap_weighted_col_sum_eq_productBasis_diag
          rhoAB (i, j)
    _ = ((stateSpectralWeight rhoAB.marginalA i : NNReal) : ℝ) := hdiag_sum
