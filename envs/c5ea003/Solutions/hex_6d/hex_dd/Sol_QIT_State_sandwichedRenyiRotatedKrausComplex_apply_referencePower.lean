-- Prove2me | solution 1 for QIT.State.sandwichedRenyiRotatedKrausComplex_apply_referencePower
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:34:58.140815+00:00
-- url     : https://prove2.me/submissions/871970c2-eef6-4396-b21a-58ebc457c7dc

import Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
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
import Theorems.hex_d8.hex_0b.Thm_QIT_MatrixMap_ofKraus_conjugated_apply
import Theorems.hex_8f.hex_53.Thm_QIT_cMatrixPosDefComplexPower_mul_rpow_mul_star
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





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix) (z : ℂ) :
    MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z)
        (CFC.rpow σ.matrix (1 + 2 * z.re)) =
      CFC.rpow τ.matrix (1 + 2 * z.re) := by
  let T : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ z
  let S : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-z)
  have hSσ :
      S * CFC.rpow σ.matrix (1 + 2 * z.re) * star S = σ.matrix := by
    have h :=
      cMatrixPosDefComplexPower_mul_rpow_mul_star hσ (-z) (1 + 2 * z.re)
    have hexp : 1 + 2 * z.re + 2 * (-z).re = (1 : ℝ) := by
      simp
    rw [hexp] at h
    have hpow_one : CFC.rpow σ.matrix (1 : ℝ) = σ.matrix :=
      CFC.rpow_one σ.matrix
        (ha := Matrix.nonneg_iff_posSemidef.mpr hσ.posSemidef)
    simpa [S] using h.trans hpow_one
  have hTτ :
      T * τ.matrix * star T = CFC.rpow τ.matrix (1 + 2 * z.re) := by
    have h := cMatrixPosDefComplexPower_mul_rpow_mul_star hτ z (1 : ℝ)
    have hpow_one : CFC.rpow τ.matrix (1 : ℝ) = τ.matrix :=
      CFC.rpow_one τ.matrix
        (ha := Matrix.nonneg_iff_posSemidef.mpr hτ.posSemidef)
    rw [hpow_one] at h
    simpa [T, add_comm] using h
  calc
    MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z)
        (CFC.rpow σ.matrix (1 + 2 * z.re)) =
        T * MatrixMap.ofKraus K
            (S * CFC.rpow σ.matrix (1 + 2 * z.re) * star S) * star T := by
          simpa [sandwichedRenyiRotatedKrausComplex, T, S] using
            MatrixMap.ofKraus_conjugated_apply K T S
              (CFC.rpow σ.matrix (1 + 2 * z.re))
    _ = T * MatrixMap.ofKraus K σ.matrix * star T := by rw [hSσ]
    _ = T * τ.matrix * star T := by rw [hτK]
    _ = CFC.rpow τ.matrix (1 + 2 * z.re) := hTτ
