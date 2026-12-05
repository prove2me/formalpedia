-- Prove2me | solution 1 for QIT.State.state_rpow_one_div_psdTracePower_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:32:41.883928+00:00
-- url     : https://prove2.me/submissions/cd5f625e-f64b-4fe1-af49-369cf3adc371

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
    (σ : State a) (hσ : σ.matrix.PosDef) (α : ℝ) (hα_pos : 0 < α) :
    psdTracePower (CFC.rpow σ.matrix (1 / α))
        (σ.rpowMatrix_posSemidef (1 / α)) α = 1 := by
  have hσ_nonneg : 0 ≤ σ.matrix :=
    Matrix.nonneg_iff_posSemidef.mpr hσ.posSemidef
  have hα_nonneg : 0 ≤ α := le_of_lt hα_pos
  have hone_div_nonneg : 0 ≤ 1 / α := by positivity
  have hα_ne_zero : α ≠ 0 := ne_of_gt hα_pos
  have hpow :
      CFC.rpow (CFC.rpow σ.matrix (1 / α)) α =
        CFC.rpow σ.matrix (1 : ℝ) := by
    calc
      CFC.rpow (CFC.rpow σ.matrix (1 / α)) α =
          CFC.rpow σ.matrix ((1 / α) * α) := by
            exact CFC.rpow_rpow_of_exponent_nonneg σ.matrix
              (1 / α) α hone_div_nonneg hα_nonneg hσ_nonneg
      _ = CFC.rpow σ.matrix (1 : ℝ) := by
            congr 1
            field_simp [hα_ne_zero]
  have hone : CFC.rpow σ.matrix (1 : ℝ) = σ.matrix :=
    CFC.rpow_one σ.matrix (ha := hσ_nonneg)
  rw [psdTracePower, hpow, hone, σ.trace_eq_one]
  norm_num
