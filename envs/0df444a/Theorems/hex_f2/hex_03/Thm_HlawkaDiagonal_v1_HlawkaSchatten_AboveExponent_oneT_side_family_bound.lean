-- Prove2me | Theorems.hex_f2.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_side_family_bound
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_side_family_bound
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:21:51.969397+00:00
-- url     : https://prove2.me/theorems/f20320ba-064c-5374-a276-a0f8425e31f7
-- title:
--   oneT_side_family_bound
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.oneT_side_family_bound.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/OneTSideFamily.lean; Git blob 8360b7ea1de0d8360233d876cf719b0a79251c4b; source SHA-256 5c5a5756521fea1deeecb5e206858bbb75912c662d458f25f5c5794d76cbae4c; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
import Theorems.hex_a7.hex_79.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_side_cubic_bound
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original side family is strict throughout its full closed parameter domain. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_side_family_bound {a b c D A B d t : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hcb : c < b)
    (hD : 0 < D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMcube : 64 * A ^ 3 ≤ 243 * (D * (b ^ 2 - c ^ 2) / (2 * a ^ 3)))
    (hNsquare : B ^ 2 ≤ D * b / a ^ 2) (hcoeff : 1 < A + B + D / (2 * a))
    (hd : 0 ≤ d) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * d ^ 2 * (a - (b - c * t) * d) * (1 - t ^ 2) < D * (1 + d) ^ 2 := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
