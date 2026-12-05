-- Prove2me | solution 1 for QIT.State.sandwichedRenyiRotatedKrausComplex_isUnital_of_re_eq_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:35:39.604083+00:00
-- url     : https://prove2.me/submissions/cb1b84f3-2810-47fc-aea7-741ca85db19d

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
import Theorems.hex_6d.hex_dd.Thm_QIT_State_sandwichedRenyiRotatedKrausComplex_apply_referencePower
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
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z)
      (1 : CMatrix a) = (1 : CMatrix b) := by
  have h :=
    sandwichedRenyiRotatedKrausComplex_apply_referencePower
      σ hσ τ hτ K hτK z
  have hexp : 1 + 2 * z.re = (0 : ℝ) := by
    rw [hz]
    ring
  have hσpow :
      CFC.rpow σ.matrix (1 + 2 * z.re) = (1 : CMatrix a) := by
    rw [hexp]
    exact CFC.rpow_zero σ.matrix
      (ha := Matrix.nonneg_iff_posSemidef.mpr hσ.posSemidef)
  have hτpow :
      CFC.rpow τ.matrix (1 + 2 * z.re) = (1 : CMatrix b) := by
    rw [hexp]
    exact CFC.rpow_zero τ.matrix
      (ha := Matrix.nonneg_iff_posSemidef.mpr hτ.posSemidef)
  rwa [hσpow, hτpow] at h
