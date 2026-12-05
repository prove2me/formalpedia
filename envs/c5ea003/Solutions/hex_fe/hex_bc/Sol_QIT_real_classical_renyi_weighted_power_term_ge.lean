-- Prove2me | solution 1 for QIT.real_classical_renyi_weighted_power_term_ge
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:44:04.21596+00:00
-- url     : https://prove2.me/submissions/a9ce17fa-58ac-4b91-8fa8-802a43d37479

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
import Theorems.hex_ac.hex_5d.Thm_QIT_real_sum_weighted_rpow_le_rpow_weighted_sum

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/
















/-!
# Sandwiched Renyi DPI domain support

Finite/PSD domain APIs, interpolation kernels, MatrixMap support, classical
finite-channel power inequalities, and dual-parameter algebra.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation











end ComplexInterpolation



































namespace QIT.MatrixMap

section L2OperatorEndpoint

open scoped Matrix.Norms.L2Operator





















end L2OperatorEndpoint





















end QIT.MatrixMap



variable {ι : Type*} [Fintype ι]

theorem solution
    {p q t : ι → ℝ} {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le_one : α ≤ 1)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hq_pos : ∀ i, 0 < q i)
    (ht_nonneg : ∀ i, 0 ≤ t i)
    (hQ_pos : 0 < ∑ i, q i * t i) :
    ∑ i, t i * p i ^ α * q i ^ (1 - α) ≤
      (∑ i, p i * t i) ^ α * (∑ i, q i * t i) ^ (1 - α) := by
  classical
  let P : ℝ := ∑ i, p i * t i
  let Q : ℝ := ∑ i, q i * t i
  let weight : ι → ℝ := fun i => q i * t i / Q
  let value : ι → ℝ := fun i => p i / q i
  have hQ_ne : Q ≠ 0 := ne_of_gt (by simpa [Q] using hQ_pos)
  have hQ_nonneg : 0 ≤ Q := le_of_lt (by simpa [Q] using hQ_pos)
  have hP_nonneg : 0 ≤ P := by
    dsimp [P]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp_nonneg i) (ht_nonneg i)
  have hweight_nonneg : ∀ i, 0 ≤ weight i := by
    intro i
    exact div_nonneg (mul_nonneg (le_of_lt (hq_pos i)) (ht_nonneg i)) hQ_nonneg
  have hweight_sum : ∑ i, weight i = 1 := by
    calc
      ∑ i, weight i = (∑ i, q i * t i) / Q := by
          simp [weight, Finset.sum_div]
      _ = Q / Q := by rfl
      _ = 1 := div_self hQ_ne
  have hvalue_nonneg : ∀ i, 0 ≤ value i := by
    intro i
    exact div_nonneg (hp_nonneg i) (le_of_lt (hq_pos i))
  have hweighted_eq : ∑ i, weight i * value i = P / Q := by
    calc
      ∑ i, weight i * value i =
          ∑ i, (p i * t i) / Q := by
            apply Finset.sum_congr rfl
            intro i _
            have hqi_ne : q i ≠ 0 := ne_of_gt (hq_pos i)
            dsimp [weight, value]
            field_simp [hqi_ne, hQ_ne]
      _ = (∑ i, p i * t i) / Q := by
            rw [Finset.sum_div]
      _ = P / Q := by rfl
  have hjensen :
      ∑ i, weight i * value i ^ α ≤ (P / Q) ^ α := by
    rw [← hweighted_eq]
    exact real_sum_weighted_rpow_le_rpow_weighted_sum hα_nonneg hα_le_one
      hweight_nonneg hweight_sum hvalue_nonneg
  have hright_eq :
      Q * (∑ i, weight i * value i ^ α) =
        ∑ i, t i * p i ^ α * q i ^ (1 - α) := by
    calc
      Q * (∑ i, weight i * value i ^ α) =
          ∑ i, Q * (weight i * value i ^ α) := by
            rw [Finset.mul_sum]
      _ = ∑ i, t i * p i ^ α * q i ^ (1 - α) := by
            apply Finset.sum_congr rfl
            intro i _
            have hqi : 0 < q i := hq_pos i
            have hqi_ne : q i ≠ 0 := ne_of_gt hqi
            have hp_i_nonneg : 0 ≤ p i := hp_nonneg i
            have hq_i_nonneg : 0 ≤ q i := le_of_lt hqi
            calc
              Q * (weight i * value i ^ α) =
                  q i * t i * (p i / q i) ^ α := by
                    dsimp [weight, value]
                    field_simp [hQ_ne]
              _ = q i * t i * (p i ^ α / q i ^ α) := by
                    rw [Real.div_rpow hp_i_nonneg hq_i_nonneg]
              _ = t i * p i ^ α * (q i ^ (1 : ℝ) / q i ^ α) := by
                    rw [Real.rpow_one]
                    ring
              _ = t i * p i ^ α * q i ^ (1 - α) := by
                    rw [← Real.rpow_sub hqi 1 α]
  have hleft_eq :
      P ^ α * Q ^ (1 - α) = Q * (P / Q) ^ α := by
    have hP_div_nonneg : 0 ≤ P / Q := div_nonneg hP_nonneg hQ_nonneg
    calc
      P ^ α * Q ^ (1 - α) =
          (Q * (P / Q)) ^ α * Q ^ (1 - α) := by
            rw [mul_div_cancel₀ P hQ_ne]
      _ = (Q ^ α * (P / Q) ^ α) * Q ^ (1 - α) := by
            rw [Real.mul_rpow hQ_nonneg hP_div_nonneg]
      _ = (P / Q) ^ α * (Q ^ α * Q ^ (1 - α)) := by
            ring
      _ = (P / Q) ^ α * Q ^ (α + (1 - α)) := by
            rw [Real.rpow_add (by simpa [Q] using hQ_pos) α (1 - α)]
      _ = (P / Q) ^ α * Q := by
            have hexp : α + (1 - α) = 1 := by ring
            rw [hexp, Real.rpow_one]
      _ = Q * (P / Q) ^ α := by
            ring
  calc
    ∑ i, t i * p i ^ α * q i ^ (1 - α) =
        Q * (∑ i, weight i * value i ^ α) := hright_eq.symm
    _ ≤ Q * (P / Q) ^ α :=
        mul_le_mul_of_nonneg_left hjensen hQ_nonneg
    _ = P ^ α * Q ^ (1 - α) := hleft_eq.symm
    _ = (∑ i, p i * t i) ^ α * (∑ i, q i * t i) ^ (1 - α) := by rfl
