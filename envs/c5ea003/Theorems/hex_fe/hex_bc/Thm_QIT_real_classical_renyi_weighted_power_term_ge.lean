-- Prove2me | Theorems.hex_fe.hex_bc.Thm_QIT_real_classical_renyi_weighted_power_term_ge
-- name    : QIT.real_classical_renyi_weighted_power_term_ge
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:43:57.797819+00:00
-- url     : https://prove2.me/theorems/febc5e80-8566-50e6-a645-42be8ba9deeb
-- title:
--   Pointwise scalar log-sum inequality in the reverse direction for
-- statement:
--   Pointwise scalar log-sum inequality in the reverse direction for
--   `0 ≤ α ≤ 1`, the classical Renyi DPI range with negative logarithmic
--   prefactor.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/Domain.lean#L918-L1018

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



variable {ι : Type*} [Fintype ι]

theorem QIT.real_classical_renyi_weighted_power_term_ge
    {p q t : ι → ℝ} {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le_one : α ≤ 1)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hq_pos : ∀ i, 0 < q i)
    (ht_nonneg : ∀ i, 0 ≤ t i)
    (hQ_pos : 0 < ∑ i, q i * t i) :
    ∑ i, t i * p i ^ α * q i ^ (1 - α) ≤
      (∑ i, p i * t i) ^ α * (∑ i, q i * t i) ^ (1 - α) := by sorry
