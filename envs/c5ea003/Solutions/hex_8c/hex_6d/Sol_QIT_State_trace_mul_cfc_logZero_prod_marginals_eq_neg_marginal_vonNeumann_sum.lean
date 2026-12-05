-- Prove2me | solution 1 for QIT.State.trace_mul_cfc_logZero_prod_marginals_eq_neg_marginal_vonNeumann_sum
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:46:07.103376+00:00
-- url     : https://prove2.me/submissions/ac69f22c-5cae-456d-9f25-88b5ec1b61a0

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
import Theorems.hex_ba.hex_e4.Thm_QIT_BinaryHypothesisTest_productMarginalNussbaumSzkolaModel_weighted_log_product
import Theorems.hex_c7.hex_2e.Thm_QIT_BinaryHypothesisTest_productMarginalNussbaumSzkolaOverlap_weighted_col_sum_eq_productBasis_diag
import Theorems.hex_65.hex_1d.Thm_QIT_BinaryHypothesisTest_productMarginalNussbaumSzkolaOverlap_weighted_fst_sum
import Theorems.hex_4f.hex_8d.Thm_QIT_BinaryHypothesisTest_productMarginalNussbaumSzkolaOverlap_weighted_snd_sum
import Theorems.hex_86.hex_fd.Thm_QIT_BinaryHypothesisTest_productMarginal_matrix_eq_productEigenbasis_diagonal
import Theorems.hex_19.hex_a9.Thm_QIT_Matrix_trace_mul_unitary_conj_diagonal_right_re
import Theorems.hex_96.hex_d4.Thm_QIT_State_spectralWeight_mul_log_div_log_two_eq_neg_vonNeumann
import Theorems.hex_4f.hex_8f.Thm_QIT_cfc_unitary_conj_diagonal_ofReal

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



namespace QIT.Matrix

variable {α : Type u} [Fintype α] [DecidableEq α]







end QIT.Matrix

namespace QIT.Channel

variable {α : Type u} [Fintype α] [DecidableEq α]



end QIT.Channel

open QIT
open QIT.State

variable {a : Type u} {b : Type v} {c : Type w} {d : Type x}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

theorem solution
    (ρ : State (Prod a b)) :
    ((ρ.matrix * cfc (fun x : ℝ => if x = 0 then 0 else Real.log x)
        (ρ.marginalA.prod ρ.marginalB).matrix).trace).re / Real.log 2 =
      -(ρ.marginalA.vonNeumann + ρ.marginalB.vonNeumann) := by
  classical
  let τ : State (Prod a b) := ρ.marginalA.prod ρ.marginalB
  let Uprod : Matrix.unitaryGroup (Prod a b) ℂ :=
    BinaryHypothesisTest.productMarginalEigenvectorUnitary ρ
  let coeff : Prod a b → ℝ := fun y =>
    ((star (Uprod : CMatrix (Prod a b)) * ρ.matrix *
      (Uprod : CMatrix (Prod a b))) y y).re
  let mu : Prod a b → ℝ := fun y =>
    ((BinaryHypothesisTest.productMarginalSpectralWeight ρ y : NNReal) : ℝ)
  let muA : a → ℝ := fun i =>
    ((BinaryHypothesisTest.stateSpectralWeight ρ.marginalA i : NNReal) : ℝ)
  let muB : b → ℝ := fun j =>
    ((BinaryHypothesisTest.stateSpectralWeight ρ.marginalB j : NNReal) : ℝ)
  let w : Prod a b → ℝ := fun y =>
    ∑ x : Prod a b,
      ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) *
        ((BinaryHypothesisTest.productMarginalNussbaumSzkolaOverlap ρ x y : NNReal) : ℝ)
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else Real.log x
  have hτspec :
      τ.matrix = (Uprod : CMatrix (Prod a b)) *
        (Matrix.diagonal fun y : Prod a b => ((mu y : ℝ) : ℂ)) *
        star (Uprod : CMatrix (Prod a b)) := by
    simpa [τ, Uprod, mu] using
      BinaryHypothesisTest.productMarginal_matrix_eq_productEigenbasis_diagonal ρ
  have hlogτ :
      cfc f τ.matrix = (Uprod : CMatrix (Prod a b)) *
        (Matrix.diagonal fun y : Prod a b => ((f (mu y) : ℝ) : ℂ)) *
        star (Uprod : CMatrix (Prod a b)) := by
    rw [hτspec]
    exact cfc_unitary_conj_diagonal_ofReal Uprod mu f
  have hf_log : ∀ y : Prod a b, f (mu y) = Real.log (mu y) := by
    intro y
    by_cases hy : mu y = 0
    · simp [f, hy]
    · simp [f, hy]
  have hcoeff : ∀ y : Prod a b, coeff y = w y := by
    intro y
    simpa [coeff, w, Uprod] using
      (BinaryHypothesisTest.productMarginalNussbaumSzkolaOverlap_weighted_col_sum_eq_productBasis_diag
        ρ y).symm
  have hfst : ∀ i : a, ∑ j : b, w (i, j) = muA i := by
    intro i
    rw [Finset.sum_comm]
    simpa [w, muA] using
      BinaryHypothesisTest.productMarginalNussbaumSzkolaOverlap_weighted_fst_sum ρ i
  have hsnd : ∀ j : b, ∑ i : a, w (i, j) = muB j := by
    intro j
    rw [Finset.sum_comm]
    simpa [w, muB] using
      BinaryHypothesisTest.productMarginalNussbaumSzkolaOverlap_weighted_snd_sum ρ j
  have hsum :
      ∑ y : Prod a b, coeff y * f (mu y) =
        (∑ i : a, muA i * Real.log (muA i)) +
          (∑ j : b, muB j * Real.log (muB j)) := by
    calc
      ∑ y : Prod a b, coeff y * f (mu y) =
          ∑ y : Prod a b, w y * Real.log (mu y) := by
            refine Finset.sum_congr rfl ?_
            intro y _hy
            rw [hcoeff y, hf_log y]
      _ = ∑ y : Prod a b, w y *
            (Real.log (muA y.1) + Real.log (muB y.2)) := by
            refine Finset.sum_congr rfl ?_
            intro y _hy
            simpa [w, mu, muA, muB] using
              BinaryHypothesisTest.productMarginalNussbaumSzkolaModel_weighted_log_product ρ y
      _ = (∑ i : a, ∑ j : b, w (i, j) * Real.log (muA i)) +
          (∑ i : a, ∑ j : b, w (i, j) * Real.log (muB j)) := by
            rw [Fintype.sum_prod_type]
            simp [mul_add, Finset.sum_add_distrib]
      _ = (∑ i : a, (∑ j : b, w (i, j)) * Real.log (muA i)) +
          (∑ j : b, (∑ i : a, w (i, j)) * Real.log (muB j)) := by
            congr 1
            · refine Finset.sum_congr rfl ?_
              intro i _hi
              simp [Finset.sum_mul]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro j _hj
              simp [Finset.sum_mul]
      _ = (∑ i : a, muA i * Real.log (muA i)) +
          (∑ j : b, muB j * Real.log (muB j)) := by
            simp [hfst, hsnd]
  have htrace :
      ((ρ.matrix * cfc f τ.matrix).trace).re =
        ∑ y : Prod a b, coeff y * f (mu y) := by
    rw [hlogτ]
    simpa [coeff] using
      Matrix.trace_mul_unitary_conj_diagonal_right_re Uprod ρ.matrix
        (fun y : Prod a b => f (mu y))
  have hA : (∑ i : a, muA i * Real.log (muA i)) / Real.log 2 =
      -ρ.marginalA.vonNeumann := by
    simpa [muA] using
      State.spectralWeight_mul_log_div_log_two_eq_neg_vonNeumann ρ.marginalA
  have hB : (∑ j : b, muB j * Real.log (muB j)) / Real.log 2 =
      -ρ.marginalB.vonNeumann := by
    simpa [muB] using
      State.spectralWeight_mul_log_div_log_two_eq_neg_vonNeumann ρ.marginalB
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  calc
    ((ρ.matrix * cfc (fun x : ℝ => if x = 0 then 0 else Real.log x)
        (ρ.marginalA.prod ρ.marginalB).matrix).trace).re / Real.log 2 =
        ((ρ.matrix * cfc f τ.matrix).trace).re / Real.log 2 := by rfl
    _ = ((∑ i : a, muA i * Real.log (muA i)) +
          (∑ j : b, muB j * Real.log (muB j))) / Real.log 2 := by
          rw [htrace, hsum]
    _ = -(ρ.marginalA.vonNeumann + ρ.marginalB.vonNeumann) := by
          rw [show ((∑ i : a, muA i * Real.log (muA i)) +
                (∑ j : b, muB j * Real.log (muB j))) / Real.log 2 =
              (∑ i : a, muA i * Real.log (muA i)) / Real.log 2 +
                (∑ j : b, muB j * Real.log (muB j)) / Real.log 2 by
            field_simp [hlog_ne]]
          rw [hA, hB]
          ring
