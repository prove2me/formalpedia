-- Prove2me | Theorems.hex_de.hex_7c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_vertex_primal_strict
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.low_vertex_primal_strict
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T03:21:12.166489+00:00
-- url     : https://prove2.me/theorems/de7c6a97-b8e0-5580-bc13-4edb1cdcfbc8
-- title:
--   low_vertex_primal_strict
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.SharpTriple.low_vertex_primal_strict.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/MainLowVertexPrimal.lean; Git blob b44b3b89661eb89f2417bcc7a684ae4e22dafdaf; source SHA-256 ce439632ead9ce6c7c303d566966ad293ecde46af3c332d1baedf9648874121d; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_64.hex_6f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_LowActualExponent
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_62.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowDIdentity
import Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
import Definitions.hex_53.hex_c2.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualTEndpointTransport
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_74.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_LowAngularParameterPayment
import Definitions.hex_83.hex_1d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualArguments
import Definitions.hex_f3.hex_45.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualFeatures
import Definitions.hex_7e.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowActualTScore
import Definitions.hex_73.hex_1e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowVertexPrimal
import Definitions.hex_7f.hex_3e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportAffine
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
import Theorems.hex_40.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_check_sound
import Theorems.hex_4f.hex_61.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_real_d_multiplier_caps
import Theorems.hex_87.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_actual_interpolated_support
import Theorems.hex_09.hex_4b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_d_functional_actual_identity
import Theorems.hex_4c.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_t_score_le_canonical_endpoints
import Theorems.hex_f2.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_two_d_parameter_excess_bound
import Theorems.hex_1f.hex_e3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_lowTrialLine
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- Both finite endpoint bounds give the full strict vertex bound with SAME actual input-sum payment. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.low_vertex_primal_strict {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (R : Fin 2 → Checks.Support.Row)
    (hbind : ∀ k, P.check k.val (R k) = true) (hcheck : ∀ k, (R k).check = true)
    (htag : P.ProjectionContains (Y.columnAbsRatio 2 2 2 ^ (p - 1))) :
    Y.lowVertexPrimal P <
      (2 - lowTrialLine (1 / (p - 1))) * (∑ j : Fin 3, (P.point j : ℝ)) +
      lowTrialLine (1 / (p - 1)) + (∑ j : Fin 4, (P.e j : ℝ)) + (P.u : ℝ) +
      (lowTrialLine (1 / (p - 1)) - sharpReciprocal p) *
        (inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) - 1) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
