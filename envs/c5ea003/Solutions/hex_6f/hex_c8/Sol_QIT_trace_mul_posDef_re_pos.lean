-- Prove2me | solution 1 for QIT.trace_mul_posDef_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:49:08.005416+00:00
-- url     : https://prove2.me/submissions/fff170ca-b1d7-4ba2-810c-8d357c4b4f99

import Definitions.hex_b8.hex_cd.Def_QIT_Information_Renyi_Renyi
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Quantum Renyi divergences

Petz and sandwiched Renyi divergences defined via `CFC.rpow`, plus their
tensor-power additivity under `State.prod` (Kronecker product). This is the
FQAEP engine layer — the Renyi family is the workhorse of the finite-N AEP
and one-shot decoupling bounds.

The definitions expose positive-definite input witnesses and order-domain
witnesses `0 < α`, `α ≠ 1` as API preconditions. The witnesses are not
computationally used by `CFC.rpow`, but they keep downstream theorem
statements aligned with the mathematical domain.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

open QIT

universe u v



variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem solution {A B : CMatrix a} [Nonempty a]
    (hA : A.PosDef) (hB : B.PosDef) :
    0 < ((A * B).trace).re := by
  let S := psdSqrt A
  have hS_hm : S.IsHermitian := psdSqrt_isHermitian A
  have hS_posdef : S.PosDef := by
    rw [show S = CFC.rpow A (1 / 2 : ℝ) by
      simp [S, psdSqrt, CFC.sqrt_eq_rpow]]
    change (A ^ (1 / 2 : ℝ)).PosDef
    rw [CFC.rpow_eq_cfc_real (a := A) (y := (1 / 2 : ℝ))
      (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)]
    rw [hA.isHermitian.cfc_eq]
    rw [Matrix.IsHermitian.cfc]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe :
      IsUnit (hA.isHermitian.eigenvectorUnitary : CMatrix a))]
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have hr : 0 < hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (hA.eigenvalues_pos i) (1 / 2 : ℝ)
    show 0 < ((hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) : ℝ) : ℂ)
    exact_mod_cast hr
  have hpsd : (S * B * S).PosDef := by
    have h := hB.mul_mul_conjTranspose_same (B := S) ?_
    · rwa [hS_hm.eq] at h
    · exact Matrix.vecMul_injective_of_isUnit hS_posdef.isUnit
  have hEq : (A * B).trace = (S * B * S).trace := by
    have hsqrt : S * S = A := by
      simpa [S] using psdSqrt_mul_self_of_posSemidef hA.posSemidef
    rw [← hsqrt]
    calc
      ((S * S) * B).trace = (S * (S * B)).trace := by
        rw [Matrix.mul_assoc]
      _ = ((S * B) * S).trace := by
        rw [Matrix.trace_mul_comm]
      _ = (S * B * S).trace := by
        rw [Matrix.mul_assoc]
  rw [hEq]
  exact (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hpsd)).1
