-- Prove2me | Theorems.hex_e1.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.normalized_pair_sum_le
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T21:54:40.128105+00:00
-- url     : https://prove2.me/theorems/e17046ad-8a77-5dbe-80bd-cf5840199a82
-- title:
--   normalized_pair_sum_le
-- statement:
--   The unchanged original support theorem HlawkaSchatten.DiagonalConstruction.normalized_pair_sum_le.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/DiagonalConstruction/ScalarBounds.lean; Git blob b3c0f8e0e773032639eae35f74a199a1a1ad13d9; source SHA-256 812415bcc3c537db5895a3c23cea704c074f3ce799374090c1b552b1e4becd36; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_ca.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_ScalarBounds
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_7c.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_weighted_abs_rpow_div
import Theorems.hex_ee.hex_f6.Thm_HlawkaSchatten_DiagonalConstruction_weighted_lp_power
import Theorems.hex_89.hex_4e.Thm_HlawkaSchatten_convexOn_abs_rpow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- The full total-norm-dependent envelope before dividing by the pair gap. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.normalized_pair_sum_le {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hS : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z = 1) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + z) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + z) ≤
      2 * scalarEnvelopeRoot p (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z)) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
