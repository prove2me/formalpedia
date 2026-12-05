-- Prove2me | solution 1 for QIT.State.spectralWeight_mul_log_div_log_two_eq_neg_vonNeumann
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:32:41.823293+00:00
-- url     : https://prove2.me/submissions/2a897f84-4644-452a-a90f-3e515aaf9c4c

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


namespace QIT

universe u v

noncomputable section

open scoped ComplexOrder MatrixOrder NNReal ENNReal Topology
open Filter Matrix Polynomial

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

namespace BinaryHypothesisTest







































































end BinaryHypothesisTest

namespace State

/-- Entropy as the spectral-weight sum used by the Nussbaum--Szkola models. -/
theorem vonNeumann_eq_neg_sum_stateSpectralWeight (ρ : State a) :
    ρ.vonNeumann =
      -∑ x : a, xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) := by
  unfold State.vonNeumann BinaryHypothesisTest.stateSpectralWeight
  congr 1

/-- Change-of-base bridge for the entropy summand used in spectral sums. -/
private lemma xlog2_mul_log_two {x : ℝ} (hx : 0 ≤ x) :
    xlog2 x * Real.log 2 = x * Real.log x := by
  by_cases hzx : x = 0
  · simp [xlog2, hzx, Real.log_zero]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    simp only [xlog2, if_neg (ne_of_gt hxp), log2]
    field_simp



end State

end

end QIT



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

namespace QIT.BinaryHypothesisTest







































































end QIT.BinaryHypothesisTest

open QIT
open QIT.State

theorem solution
    (ρ : State a) :
    (∑ x : a,
        ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) *
          Real.log ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) /
      Real.log 2 =
        -ρ.vonNeumann := by
  classical
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have hmul :
      (∑ x : a,
          xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) *
        Real.log 2 =
      ∑ x : a,
        ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) *
          Real.log ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro x _hx
    exact xlog2_mul_log_two (NNReal.coe_nonneg _)
  have hdiv :
      (∑ x : a,
          ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) *
            Real.log ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) /
        Real.log 2 =
      ∑ x : a,
        xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) := by
    calc
      ((∑ x : a,
          ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) *
            Real.log ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) /
          Real.log 2) =
        ((∑ x : a,
          xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) *
          Real.log 2) / Real.log 2 := by
          rw [hmul]
      _ = ∑ x : a,
          xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) := by
          field_simp [hlog_ne]
  rw [hdiv, vonNeumann_eq_neg_sum_stateSpectralWeight]
  ring
