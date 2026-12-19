-- Prove2me | Theorems.hex_fb.hex_a8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_inversePower_shift
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_inversePower_shift
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T21:51:37.174791+00:00
-- url     : https://prove2.me/theorems/fba8737f-5b13-5ba3-8d66-100ca7a4692b
-- title:
--   weighted_inversePower_shift
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.weighted_inversePower_shift.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/InversePowerComparison.lean; Git blob 0c4d81373e03a8e2e8c2ec38f4e892135939744b; source SHA-256 b4ab0bd2191c5ed1fa55ce9efde52e68151279e8b7938e31bd2b014ba84d26cc; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_cd.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_add
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
import Theorems.hex_c3.hex_c1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_signedPower_neg
import Theorems.hex_8c.hex_d2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_signedPower_zero
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The weighted signed inverse-power comparison for each of the actual D/T alternatives. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_inversePower_shift {s a b x y r u : ℝ} (hs : 1 < s)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hC : a * x + b * y ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hcase : (0 < r ∧ r < 1 ∧ x ≤ 1 ∧ y ≤ 1) ∨
      (0 ≤ r ∧ r ≤ 1 ∧ 0 < x ^ s - r ∧ 0 < y ^ s - r) ∨ r < 0) :
    r * (a * _root_.HlawkaSchatten.signedPower (1 / s) (x ^ s - u * r) +
        b * _root_.HlawkaSchatten.signedPower (1 / s) (y ^ s - u * r)) ≤
      r * (_root_.HlawkaSchatten.signedPower (1 / s) (1 - u * r) + (a * x + b * y) - 1) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
