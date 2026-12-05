-- Prove2me | solution 1 for QIT.BinaryHypothesisTest.productMarginalNussbaumSzkolaModel_weighted_log_product
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:32.486674+00:00
-- url     : https://prove2.me/submissions/600371e9-6047-466e-9a63-891a2adc7b50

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
import Theorems.hex_b9.hex_3b.Thm_QIT_BinaryHypothesisTest_productMarginalNussbaumSzkolaModel_p_supportedBy_q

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
    (∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ)) *
        Real.log ((productMarginalSpectralWeight rhoAB y : NNReal) : ℝ) =
      (∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ)) *
        (Real.log ((stateSpectralWeight rhoAB.marginalA y.1 : NNReal) : ℝ) +
          Real.log ((stateSpectralWeight rhoAB.marginalB y.2 : NNReal) : ℝ)) := by
  classical
  by_cases hmu : productMarginalSpectralWeight rhoAB y = 0
  · have hcoeff_zero :
        ∑ x : Prod a b,
          ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
            ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x _hx
      have hq :
          (productMarginalNussbaumSzkolaModel rhoAB).q (x, y) = 0 := by
        simp [productMarginalNussbaumSzkolaModel, hmu]
      have hp :
          (productMarginalNussbaumSzkolaModel rhoAB).p (x, y) = 0 := by
        by_contra hp_ne
        exact (productMarginalNussbaumSzkolaModel_p_supportedBy_q rhoAB (x, y) hp_ne) hq
      have hfactor :
          ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
            ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) = 0 := by
        have hpR : (((productMarginalNussbaumSzkolaModel rhoAB).p (x, y) : NNReal) : ℝ) = 0 := by
          rw [hp]
          norm_num
        simpa [productMarginalNussbaumSzkolaModel, NNReal.coe_mul] using hpR
      exact hfactor
    simp [hcoeff_zero]
  · have hA_ne : stateSpectralWeight rhoAB.marginalA y.1 ≠ 0 :=
      (mul_ne_zero_iff.mp (by simpa [productMarginalSpectralWeight] using hmu)).1
    have hB_ne : stateSpectralWeight rhoAB.marginalB y.2 ≠ 0 :=
      (mul_ne_zero_iff.mp (by simpa [productMarginalSpectralWeight] using hmu)).2
    have hA_pos : 0 < ((stateSpectralWeight rhoAB.marginalA y.1 : NNReal) : ℝ) := by
      have hnn : (0 : NNReal) < stateSpectralWeight rhoAB.marginalA y.1 :=
        lt_of_le_of_ne (show (0 : NNReal) ≤ stateSpectralWeight rhoAB.marginalA y.1 from zero_le)
          (Ne.symm hA_ne)
      exact_mod_cast hnn
    have hB_pos : 0 < ((stateSpectralWeight rhoAB.marginalB y.2 : NNReal) : ℝ) := by
      have hnn : (0 : NNReal) < stateSpectralWeight rhoAB.marginalB y.2 :=
        lt_of_le_of_ne (show (0 : NNReal) ≤ stateSpectralWeight rhoAB.marginalB y.2 from zero_le)
          (Ne.symm hB_ne)
      exact_mod_cast hnn
    rw [productMarginalSpectralWeight, NNReal.coe_mul]
    rw [Real.log_mul hA_pos.ne' hB_pos.ne']
