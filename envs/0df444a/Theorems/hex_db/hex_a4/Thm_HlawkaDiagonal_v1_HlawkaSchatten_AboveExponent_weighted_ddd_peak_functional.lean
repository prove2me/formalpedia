-- Prove2me | Theorems.hex_db.hex_a4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_peak_functional
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_ddd_peak_functional
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:55:16.080816+00:00
-- url     : https://prove2.me/theorems/dba471c5-1e89-5b22-806b-fafb1db01ffc
-- title:
--   weighted_ddd_peak_functional
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.weighted_ddd_peak_functional.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainPeakMixture.lean; Git blob c06c3212e5bcdadced75d7707705173a02c90275; source SHA-256 ab0c1fd410425561c1139570266cfc2797e57cc22ee2bcb683341b47a55a0d69; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_73.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakMixture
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
import Theorems.hex_7f.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_coefficient
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The full original peak score, all12children and ALL three distinct multipliers use the SAME weights. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_ddd_peak_functional {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n d : ι → Fin 3 → ℝ) (E : ι → Fin 4 → ℝ) (bar xyz : Fin 3 → ℝ)
    (fee : ι → ℝ) (t L beta : ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) :
    (∑ v,w v*dddPeakFunctional (n v) xyz (d v) (E v) t L beta (fee v) y)=
      dddPeakFunctional bar xyz (fun i => ∑ v,w v*d v i) (fun j => ∑ v,w v*E v j)
        t L beta (∑ v,w v*fee v) y := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
