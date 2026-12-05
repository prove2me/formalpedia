-- Prove2me | solution 1 for QIT.BinaryHypothesisTest.productMarginalNussbaumSzkolaModel_p_supportedBy_q
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:53.412783+00:00
-- url     : https://prove2.me/submissions/6b6b13ad-384d-45dd-8934-9b9723d61d17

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
import Theorems.hex_86.hex_fd.Thm_QIT_BinaryHypothesisTest_productMarginal_matrix_eq_productEigenbasis_diagonal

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
    (productMarginalNussbaumSzkolaModel rhoAB).pDistribution.SupportedBy
      (productMarginalNussbaumSzkolaModel rhoAB).q := by
  classical
  intro xy hp
  rcases xy with ⟨x, y⟩
  by_contra hq
  have hq_zero :
      (productMarginalNussbaumSzkolaModel rhoAB).q (x, y) = 0 := hq
  have hp_nonzero :
      (productMarginalNussbaumSzkolaModel rhoAB).p (x, y) ≠ 0 := hp
  have hweight_or_overlap :
      productMarginalSpectralWeight rhoAB y = 0 ∨
        productMarginalNussbaumSzkolaOverlap rhoAB x y = 0 := by
    simpa [productMarginalNussbaumSzkolaModel, mul_eq_zero] using hq_zero
  rcases hweight_or_overlap with hweight_zero | hoverlap_zero
  · let Urho : Matrix.unitaryGroup (Prod a b) ℂ :=
      rhoAB.pos.isHermitian.eigenvectorUnitary
    let Uprod : Matrix.unitaryGroup (Prod a b) ℂ :=
      productMarginalEigenvectorUnitary rhoAB
    let sigma : State (Prod a b) := rhoAB.marginalA.prod rhoAB.marginalB
    let Dprod : CMatrix (Prod a b) :=
      Matrix.diagonal
        (fun i : Prod a b =>
          (((productMarginalSpectralWeight rhoAB i : NNReal) : ℝ) : ℂ))
    have hsigma_spec :
        sigma.matrix = (Uprod : CMatrix (Prod a b)) * Dprod *
          star (Uprod : CMatrix (Prod a b)) := by
      simpa [sigma, Uprod, Dprod] using
        productMarginal_matrix_eq_productEigenbasis_diagonal rhoAB
    have hsigma_mul :
        sigma.matrix * (Uprod : CMatrix (Prod a b)) =
          (Uprod : CMatrix (Prod a b)) * Dprod := by
      rw [hsigma_spec]
      calc
        ((Uprod : CMatrix (Prod a b)) * Dprod *
            star (Uprod : CMatrix (Prod a b))) *
            (Uprod : CMatrix (Prod a b))
            =
          (Uprod : CMatrix (Prod a b)) * Dprod *
            (star (Uprod : CMatrix (Prod a b)) *
              (Uprod : CMatrix (Prod a b))) := by
            noncomm_ring
        _ = (Uprod : CMatrix (Prod a b)) * Dprod := by
            rw [Unitary.coe_star_mul_self]
            simp
    have hsigma_col :
        ∀ k, (sigma.matrix * (Uprod : CMatrix (Prod a b))) k y = 0 := by
      intro k
      rw [hsigma_mul]
      simp [Dprod, Matrix.mul_apply, Matrix.diagonal, hweight_zero]
    let v : Prod a b → ℂ := fun i => (Uprod : CMatrix (Prod a b)) i y
    have hsigma_v : sigma.matrix.mulVec v = 0 := by
      ext k
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hsigma_col k
    have hrho_v : rhoAB.matrix.mulVec v = 0 :=
      rhoAB.matrix_supports_prod_marginals v (by simpa [sigma] using hsigma_v)
    have hrho_col :
        ∀ k, (rhoAB.matrix * (Uprod : CMatrix (Prod a b))) k y = 0 := by
      intro k
      have hk := congrFun hrho_v k
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hk
    have hleft :
        (star (Urho : CMatrix (Prod a b)) * rhoAB.matrix *
          (Uprod : CMatrix (Prod a b))) x y = 0 := by
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply, hrho_col]
    let T : CMatrix (Prod a b) :=
      star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))
    let Drho : CMatrix (Prod a b) :=
      Matrix.diagonal
        (fun i : Prod a b =>
          (((stateSpectralWeight rhoAB i : NNReal) : ℝ) : ℂ))
    have hrho_diag :
        rhoAB.matrix = (Urho : CMatrix (Prod a b)) * Drho *
          star (Urho : CMatrix (Prod a b)) := by
      simpa [Urho, Drho, Function.comp_def, stateSpectralWeight,
        Unitary.conjStarAlgAut_apply]
        using rhoAB.pos.isHermitian.spectral_theorem
    have hleft_diag :
        (star (Urho : CMatrix (Prod a b)) * rhoAB.matrix *
          (Uprod : CMatrix (Prod a b))) x y =
          (((stateSpectralWeight rhoAB x : NNReal) : ℝ) : ℂ) * T x y := by
      have hmatrix :
          star (Urho : CMatrix (Prod a b)) * rhoAB.matrix *
            (Uprod : CMatrix (Prod a b)) =
              Drho * T := by
        rw [hrho_diag]
        dsimp [Drho, T]
        calc
          star (Urho : CMatrix (Prod a b)) *
              ((Urho : CMatrix (Prod a b)) * Drho *
                star (Urho : CMatrix (Prod a b))) *
                (Uprod : CMatrix (Prod a b))
              =
                (star (Urho : CMatrix (Prod a b)) *
                  (Urho : CMatrix (Prod a b))) *
                  (Drho * (star (Urho : CMatrix (Prod a b)) *
                    (Uprod : CMatrix (Prod a b)))) := by
                noncomm_ring
          _ = Drho *
                (star (Urho : CMatrix (Prod a b)) *
                  (Uprod : CMatrix (Prod a b)) ) := by
                rw [Unitary.coe_star_mul_self]
                simp
      have hentry := congrFun (congrFun hmatrix x) y
      simpa [Drho, T, Matrix.mul_apply, Matrix.diagonal] using hentry
    have hprod_zero :
        (((stateSpectralWeight rhoAB x : NNReal) : ℝ) : ℂ) * T x y = 0 := by
      rw [← hleft_diag]
      exact hleft
    have hp_zero :
        (productMarginalNussbaumSzkolaModel rhoAB).p (x, y) = 0 := by
      rcases mul_eq_zero.mp hprod_zero with hstate | htransition
      · have hstate_real : ((stateSpectralWeight rhoAB x : NNReal) : ℝ) = 0 :=
          Complex.ofReal_eq_zero.mp hstate
        have hstate_nn : stateSpectralWeight rhoAB x = 0 := by
          apply NNReal.eq
          simpa using hstate_real
        simp [productMarginalNussbaumSzkolaModel, hstate_nn]
      · have hoverlap_nn :
          productMarginalNussbaumSzkolaOverlap rhoAB x y = 0 := by
          have hT_entry :
              ((productMarginalNussbaumSzkolaTransitionUnitary rhoAB :
                CMatrix (Prod a b)) x y) = T x y := by
            simp [productMarginalNussbaumSzkolaTransitionUnitary, T, Urho, Uprod,
              Matrix.star_eq_conjTranspose]
          apply NNReal.eq
          change Complex.normSq
              ((productMarginalNussbaumSzkolaTransitionUnitary rhoAB :
                CMatrix (Prod a b)) x y) = 0
          rw [hT_entry, htransition]
          simp [Complex.normSq]
        simp [productMarginalNussbaumSzkolaModel, hoverlap_nn]
    exact hp_nonzero hp_zero
  · have hp_zero :
        (productMarginalNussbaumSzkolaModel rhoAB).p (x, y) = 0 := by
      simp [productMarginalNussbaumSzkolaModel, hoverlap_zero]
    exact hp_nonzero hp_zero
