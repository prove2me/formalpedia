-- Prove2me | solution 1 for QIT.State.sandwichedRenyiInner_self_eq_rpow
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:59.295738+00:00
-- url     : https://prove2.me/submissions/d9e64531-49d3-4d65-ad0c-354d2ebb2cfc

import Definitions.hex_8c.hex_4b.Def_QIT_Information_Renyi_RenyiDPI_Domain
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

section ClassicalPower

variable {ι : Type*} [Fintype ι]















end ClassicalPower

namespace QIT.Classical









end QIT.Classical

open QIT
open QIT.State

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef) (α : ℝ) (hα_ne_zero : α ≠ 0) :
    sandwichedRenyiInner σ σ α = CFC.rpow σ.matrix (1 / α) := by
  let s : ℝ := (1 - α) / (2 * α)
  have hnonneg : 0 ≤ σ.matrix :=
    Matrix.nonneg_iff_posSemidef.mpr hσ.posSemidef
  have hpow_one : CFC.rpow σ.matrix (1 : ℝ) = σ.matrix :=
    CFC.rpow_one σ.matrix (ha := hnonneg)
  have hs_left :
      CFC.rpow σ.matrix s * σ.matrix = CFC.rpow σ.matrix (s + 1) := by
    calc
      CFC.rpow σ.matrix s * σ.matrix =
          CFC.rpow σ.matrix s * CFC.rpow σ.matrix (1 : ℝ) := by
            rw [hpow_one]
      _ = CFC.rpow σ.matrix (s + 1) := by
            exact (CFC.rpow_add (a := σ.matrix) (x := s) (y := 1) hσ.isUnit).symm
  have hs_total :
      CFC.rpow σ.matrix (s + 1) * CFC.rpow σ.matrix s =
        CFC.rpow σ.matrix ((s + 1) + s) := by
    exact (CFC.rpow_add (a := σ.matrix) (x := s + 1) (y := s) hσ.isUnit).symm
  have hexp : (s + 1) + s = 1 / α := by
    dsimp [s]
    field_simp [hα_ne_zero]
    ring
  unfold sandwichedRenyiInner
  change CFC.rpow σ.matrix s * σ.matrix * CFC.rpow σ.matrix s =
    CFC.rpow σ.matrix (1 / α)
  calc
    CFC.rpow σ.matrix s * σ.matrix * CFC.rpow σ.matrix s =
        (CFC.rpow σ.matrix s * σ.matrix) * CFC.rpow σ.matrix s := by
          rw [Matrix.mul_assoc]
    _ = CFC.rpow σ.matrix (s + 1) * CFC.rpow σ.matrix s := by
          rw [hs_left]
    _ = CFC.rpow σ.matrix ((s + 1) + s) := hs_total
    _ = CFC.rpow σ.matrix (1 / α) := by rw [hexp]
