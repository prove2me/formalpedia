-- Prove2me | Theorems.hex_ef.hex_58.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_functional_two_knot_strict
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.functional_two_knot_strict
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T02:20:55.674779+00:00
-- url     : https://prove2.me/theorems/ef5850fc-6092-56a8-9a51-e5788b2105e9
-- title:
--   functional_two_knot_strict
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.functional_two_knot_strict.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowFunctionalConvex.lean; Git blob 9201fdded0eb7d6f544c82fe6c73bae1a175d6fd; source SHA-256 aed3e2ef3492a088a01cf44e762332376b2d0aaeac9dcc5b8e4fbeafcca32067; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_8b.hex_b8.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowArgumentDomains
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
import Definitions.hex_02.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowScalarFunctional
import Definitions.hex_de.hex_dd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowValue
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
import Theorems.hex_ba.hex_84.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_functional_knot_value
import Theorems.hex_43.hex_04.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_scalarFunctional_convex
import Theorems.hex_66.hex_dd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_target_cast
import Theorems.hex_30.hex_76.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_low_two_knot_strict
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Original strict finite bounds at both knots pay the full CLOSED exponent segment. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.functional_two_knot_strict (P : LowParameters) (hP : P.Admissible)
    (b : Fin 2) (y : ℕ → ℕ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) (10 / 17 : ℝ))
    (hD0 : ∀ j : Fin 4, 0 ≤ y 0 j.val) (hD1 : ∀ j : Fin 4, 0 ≤ y 1 j.val)
    (hT : ∀ j : Fin 3, 0 ≤ y 2 j.val)
    (hk : ∀ knot : Fin 2, (P.expectedSignature knot.val).value (lowChoose b) y <
      ((P.expectedSignature knot.val).target : ℝ)) :
    P.functional t b y <
      (2 - ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t)) *
        (∑ j : Fin 3, (P.point j : ℝ)) +
      ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t) +
      (∑ j : Fin 4, (P.e j : ℝ)) + (P.u : ℝ) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
