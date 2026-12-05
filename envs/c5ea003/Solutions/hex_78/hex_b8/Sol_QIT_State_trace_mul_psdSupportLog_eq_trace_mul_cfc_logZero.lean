-- Prove2me | solution 1 for QIT.State.trace_mul_psdSupportLog_eq_trace_mul_cfc_logZero
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:46:31.582533+00:00
-- url     : https://prove2.me/submissions/b567f981-19cb-4732-9413-8bc516fa1f45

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
import Theorems.hex_39.hex_dc.Thm_QIT_State_psdSupportLog_embedding_eq_cfc_logZero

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
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    ((psdSupportCompress σ hσ ρ.matrix *
      State.psdLog (psdSupportCompress σ hσ σ) (psdSupportCompress_self_posDef σ hσ)).trace).re =
      ((ρ.matrix * cfc (fun x : ℝ => if x = 0 then 0 else Real.log x) σ).trace).re := by
  classical
  let V : Matrix a (psdSupportIndex σ hσ) ℂ := psdSupportIsometry σ hσ
  let ρc : CMatrix (psdSupportIndex σ hσ) := psdSupportCompress σ hσ ρ.matrix
  let L : CMatrix (psdSupportIndex σ hσ) :=
    State.psdLog (psdSupportCompress σ hσ σ) (psdSupportCompress_self_posDef σ hσ)
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else Real.log x
  have htrace : ((ρc * L).trace).re =
      ((V * (ρc * L) * Matrix.conjTranspose V).trace).re := by
    simpa [V] using
      (congrArg Complex.re (psdSupportIsometry_conj_trace σ hσ (ρc * L))).symm
  have hrec : V * ρc * Matrix.conjTranspose V = ρ.matrix := by
    simpa [V, ρc] using
      psdSupportCompress_reconstruct_of_supports
        (M := ρ.matrix) (N := σ) ρ.pos hσ hSupport
  have hlog : V * L * Matrix.conjTranspose V = cfc f σ := by
    simpa [V, L, f] using psdSupportLog_embedding_eq_cfc_logZero σ hσ
  have hmul : V * (ρc * L) * Matrix.conjTranspose V =
      (V * ρc * Matrix.conjTranspose V) * (V * L * Matrix.conjTranspose V) := by
    symm
    calc
      (V * ρc * Matrix.conjTranspose V) * (V * L * Matrix.conjTranspose V) =
          V * ρc * (Matrix.conjTranspose V * V) * L * Matrix.conjTranspose V := by
            simp [Matrix.mul_assoc]
      _ = V * ρc * L * Matrix.conjTranspose V := by
            rw [psdSupportIsometry_isometry σ hσ]
            simp [Matrix.mul_assoc]
      _ = V * (ρc * L) * Matrix.conjTranspose V := by
            simp [Matrix.mul_assoc]
  calc
    ((psdSupportCompress σ hσ ρ.matrix *
      State.psdLog (psdSupportCompress σ hσ σ) (psdSupportCompress_self_posDef σ hσ)).trace).re =
        ((ρc * L).trace).re := by rfl
    _ = ((V * (ρc * L) * Matrix.conjTranspose V).trace).re := htrace
    _ = (((V * ρc * Matrix.conjTranspose V) *
            (V * L * Matrix.conjTranspose V)).trace).re := by rw [hmul]
    _ = ((ρ.matrix * cfc f σ).trace).re := by rw [hrec, hlog]
