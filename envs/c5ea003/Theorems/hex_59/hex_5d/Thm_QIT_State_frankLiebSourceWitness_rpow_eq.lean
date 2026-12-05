-- Prove2me | Theorems.hex_59.hex_5d.Thm_QIT_State_frankLiebSourceWitness_rpow_eq
-- name    : QIT.State.frankLiebSourceWitness_rpow_eq
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:47:12.760773+00:00
-- url     : https://prove2.me/theorems/595d133e-d992-56f7-8773-fad9ac93578c
-- title:
--   The normalized Gour source witness has the expected reverse-Holder
-- statement:
--   The normalized Gour source witness has the expected reverse-Holder
--   power.
--
--   This is the matrix-power core of the low-`α` Young lower bound.  For
--   `c = (1 - α) / α` and
--   `W = σ^(-c/2) H σ^(-c/2)`, the normalized witness
--   `N = Tr[W^(-1/c)]⁻¹ W^(-1/c)` satisfies
--   `N^(1 - 1/α) = Tr[W^(-1/c)]^c W`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/FrankLieb/Concavity.lean#L673-L738

import Definitions.hex_76.hex_8b.Def_QIT_Information_Renyi_FrankLieb_Concavity
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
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
import Mathlib.Data.Fintype.Basic

namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

theorem QIT.State.frankLiebSourceWitness_rpow_eq
    [Nonempty a] {σ H : CMatrix a} (hσ : σ.PosDef) (hH : H.PosDef)
    {α c : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (hc : c = (1 - α) / α) :
    let D : CMatrix a := CFC.rpow σ (-(c / 2))
    let W : CMatrix a := D * H * D
    let y : ℝ := frankLiebSourceSigmaTerm σ H c
    let Y : CMatrix a := CFC.rpow W (-(1 / c))
    CFC.rpow ((y⁻¹ : ℝ) • Y : CMatrix a) (1 - 1 / α) =
      (y ^ c : ℝ) • W := by sorry
