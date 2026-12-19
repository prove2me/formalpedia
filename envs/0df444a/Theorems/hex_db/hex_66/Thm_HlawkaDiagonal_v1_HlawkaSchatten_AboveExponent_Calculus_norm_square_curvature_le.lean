-- Prove2me | Theorems.hex_db.hex_66.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_norm_square_curvature_le
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.norm_square_curvature_le
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:28:24.315803+00:00
-- url     : https://prove2.me/theorems/db663d9d-38ff-5973-9e83-4dccb7960f3e
-- title:
--   norm_square_curvature_le
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Calculus.norm_square_curvature_le.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/NormSquareCurvature.lean; Git blob 8c80edcf3432a6d991bce47d8328a427dddc3b8a; source SHA-256 66c8c6fef9a8332d264bfd30dbdf61e461bfac7ff304b4c74b49023dfca7fced; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_d8.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_powerQuad_le_holder
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_42.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerResidual_radial
import Theorems.hex_df.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_eq_lpNorm_rpow
import Theorems.hex_8d.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_pos
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- The original norm-square curvature expression is bounded at every nonzero vector. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.norm_square_curvature_le {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) :
    _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h ^ 2 + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v * _root_.HlawkaSchatten.DiagonalConstruction.normHessian p v h ≤ (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p h ^ 2 := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
