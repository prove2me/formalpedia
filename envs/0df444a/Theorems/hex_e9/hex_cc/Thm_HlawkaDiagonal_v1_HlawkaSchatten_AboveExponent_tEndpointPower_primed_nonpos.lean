-- Prove2me | Theorems.hex_e9.hex_cc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tEndpointPower_primed_nonpos
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.tEndpointPower_primed_nonpos
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T00:12:01.584329+00:00
-- url     : https://prove2.me/theorems/e9cc8c8e-2799-5cdf-b51d-b3dc00c42a9a
-- title:
--   tEndpointPower_primed_nonpos
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.tEndpointPower_primed_nonpos.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/TProjectionEndpointBudgets.lean; Git blob 27e6509047c15eccbf2b1852cd0115aae7466f71; source SHA-256 1a17959969ee3d1d5d1821ffc93859a2a612543aa6fa68e04aebb5753fa84bee; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_c0.hex_2f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionEndpointBudgets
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
import Theorems.hex_37.hex_aa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_angular_parameter_excess_nonpos
import Theorems.hex_d4.hex_e7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tEndpointPower_mem
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original T endpoint has nonpositive primed excess for every nonnegative multiplier. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.tEndpointPower_primed_nonpos {ell ell' G0 G1 G2 r D : ℝ}
    (hell : ell < 2) (hprime : ell ≤ ell') (hD : 0 ≤ D)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hG0 : G0 ∈ Set.Icc (0 : ℝ) 1)
    (hbudget : ell * G0 + (2 - ell) * (G1 + G2) = 2) :
    D * (ell' * tEndpointPower r G0 +
      (2 - ell') * (tEndpointPower r G1 + tEndpointPower r G2) -
        (2 + (2 - ell') * r)) ≤ 0 := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
