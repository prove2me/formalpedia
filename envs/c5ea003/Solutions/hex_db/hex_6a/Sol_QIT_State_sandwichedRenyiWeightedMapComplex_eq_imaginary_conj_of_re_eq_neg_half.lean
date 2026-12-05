-- Prove2me | solution 1 for QIT.State.sandwichedRenyiWeightedMapComplex_eq_imaginary_conj_of_re_eq_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:35:31.384455+00:00
-- url     : https://prove2.me/submissions/d79752a4-40c4-4ddd-8ab1-d6277c854b62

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
import Theorems.hex_06.hex_90.Thm_QIT_State_sandwichedRenyiWeightedMapComplex_ofReal_eq_ofKraus
import Theorems.hex_40.hex_20.Thm_QIT_cMatrixPosDefComplexPower_add
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

open QIT
open QIT.State

open RenyiDPI.Statement























































































































open scoped Matrix.Norms.L2Operator

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (z : ℂ) (X : CMatrix a) :
    let u : ℂ := z + ((1 / 2 : ℝ) : ℂ)
    let Uτ : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ u
    let Uσ : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-u)
    sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z X =
      Uτ *
        MatrixMap.ofKraus
          (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
            (((-(1 / 2 : ℝ)) : ℝ) : ℂ))
          (Uσ * X * Uσ) *
        Uτ := by
  let u : ℂ := z + ((1 / 2 : ℝ) : ℂ)
  let Uτ : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ u
  let Uσ : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-u)
  let T0 : CMatrix b :=
    cMatrixPosDefComplexPower τ.matrix hτ (((-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let S0 : CMatrix a :=
    cMatrixPosDefComplexPower σ.matrix hσ (((1 / 2 : ℝ) : ℝ) : ℂ)
  have hT_left :
      cMatrixPosDefComplexPower τ.matrix hτ z = Uτ * T0 := by
    have h :=
      cMatrixPosDefComplexPower_add hτ u (((-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hsum : u + (((-(1 / 2 : ℝ)) : ℝ) : ℂ) = z := by
      simp [u]
    rw [hsum] at h
    exact h.symm
  have hT_right :
      cMatrixPosDefComplexPower τ.matrix hτ z = T0 * Uτ := by
    have h :=
      cMatrixPosDefComplexPower_add hτ (((-(1 / 2 : ℝ)) : ℝ) : ℂ) u
    have hsum : (((-(1 / 2 : ℝ)) : ℝ) : ℂ) + u = z := by
      simp [u]
    rw [hsum] at h
    exact h.symm
  have hS_left :
      cMatrixPosDefComplexPower σ.matrix hσ (-z) = S0 * Uσ := by
    have h :=
      cMatrixPosDefComplexPower_add hσ (((1 / 2 : ℝ) : ℝ) : ℂ) (-u)
    have hsum : (((1 / 2 : ℝ) : ℝ) : ℂ) + -u = -z := by
      simp [u]
    rw [hsum] at h
    exact h.symm
  have hS_right :
      cMatrixPosDefComplexPower σ.matrix hσ (-z) = Uσ * S0 := by
    have h :=
      cMatrixPosDefComplexPower_add hσ (-u) (((1 / 2 : ℝ) : ℝ) : ℂ)
    have hsum : -u + (((1 / 2 : ℝ) : ℝ) : ℂ) = -z := by
      simp [u]
    rw [hsum] at h
    exact h.symm
  have hM :
      MatrixMap.ofKraus
          (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
            (((-(1 / 2 : ℝ)) : ℝ) : ℂ))
          (Uσ * X * Uσ) =
        T0 * MatrixMap.ofKraus K (S0 * (Uσ * X * Uσ) * S0) * T0 := by
    have hreal :=
      sandwichedRenyiWeightedMapComplex_ofReal_eq_ofKraus
        σ hσ τ hτ K (-(1 / 2 : ℝ)) (Uσ * X * Uσ)
    rw [← hreal]
    unfold sandwichedRenyiWeightedMapComplex
    change
      cMatrixPosDefComplexPower τ.matrix hτ (((-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          MatrixMap.ofKraus K
            (cMatrixPosDefComplexPower σ.matrix hσ
                (-((((-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
              (Uσ * X * Uσ) *
              cMatrixPosDefComplexPower σ.matrix hσ
                (-((((-(1 / 2 : ℝ)) : ℝ) : ℂ)))) *
          cMatrixPosDefComplexPower τ.matrix hτ (((-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        T0 * MatrixMap.ofKraus K (S0 * (Uσ * X * Uσ) * S0) * T0
    have hneg : -((((-(1 / 2 : ℝ)) : ℝ) : ℂ)) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by
      norm_num
    rw [hneg]
  unfold sandwichedRenyiWeightedMapComplex
  change
    cMatrixPosDefComplexPower τ.matrix hτ z *
        MatrixMap.ofKraus K
          (cMatrixPosDefComplexPower σ.matrix hσ (-z) * X *
            cMatrixPosDefComplexPower σ.matrix hσ (-z)) *
        cMatrixPosDefComplexPower τ.matrix hτ z =
      Uτ *
        MatrixMap.ofKraus
          (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
            (((-(1 / 2 : ℝ)) : ℝ) : ℂ))
          (Uσ * X * Uσ) *
        Uτ
  nth_rewrite 1 [hT_left]
  nth_rewrite 1 [hT_right]
  nth_rewrite 1 [hS_left]
  nth_rewrite 1 [hS_right]
  rw [hM]
  have hinside :
      (S0 * Uσ) * X * (Uσ * S0) =
        S0 * (Uσ * X * Uσ) * S0 := by
    noncomm_ring
  rw [hinside]
  noncomm_ring
