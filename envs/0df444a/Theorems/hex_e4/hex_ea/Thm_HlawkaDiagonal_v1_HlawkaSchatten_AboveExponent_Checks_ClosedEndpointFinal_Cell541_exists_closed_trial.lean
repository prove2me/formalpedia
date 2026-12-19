-- Prove2me | Theorems.hex_e4.hex_ea.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ClosedEndpointFinal_Cell541_exists_closed_trial
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell541.exists_closed_trial
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T01:29:26.869601+00:00
-- url     : https://prove2.me/theorems/e4eacab9-95cc-5a05-8d04-9c742df7a5a7
-- title:
--   exists_closed_trial
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell541.exists_closed_trial.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ClosedEndpointFinal/Cell541V4.lean; Git blob b0ad3b844a2e1959f8549c0e2367ce132461fb9b; source SHA-256 4e23036035c92589b9f429e7f7924c79bddb40df663bb6025aaf4c21924ff561; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_05.hex_ed.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell541V2
import Definitions.hex_2e.hex_d2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell541V2ExtrasV2
import Definitions.hex_6a.hex_3d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointGuards
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_be.hex_e9.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialFinal_LocalTrialCell541FinalV2
import Definitions.hex_f5.hex_38.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialFrameV2
import Definitions.hex_47.hex_5e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialMathematicsV2
import Definitions.hex_55.hex_95.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialParameterFrame
import Definitions.hex_02.hex_13.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialPayments
import Definitions.hex_6f.hex_e7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate
import Definitions.hex_b3.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_8e.hex_38.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientFrameV2
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Definitions.hex_6d.hex_cf.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointFrame
import Definitions.hex_04.hex_43.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointPaymentsV2
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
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
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq
import Theorems.hex_bb.hex_9b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell541V2_extra_checked
import Theorems.hex_64.hex_07.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell541V2_graph_checked
import Theorems.hex_e3.hex_1e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialFinal_Cell541_graph_checked
import Theorems.hex_2c.hex_92.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_exists_canonical_trial
import Theorems.hex_f5.hex_21.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_left_paid
import Theorems.hex_e3.hex_f5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_lower_paid
import Theorems.hex_fa.hex_06.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_parameterCheck_sound
import Theorems.hex_91.hex_f3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_parameterFrame_contains
import Theorems.hex_1d.hex_37.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_normalized_model_enclosed
import Theorems.hex_aa.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_half0_model
import Theorems.hex_fc.hex_3f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_half1_model
import Theorems.hex_9a.hex_ae.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_half2_model
import Theorems.hex_b0.hex_9c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_original_projected_trial_close
import Theorems.hex_85.hex_d3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_payments_sound
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.Cell541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.Cell541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell541
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell541.exists_closed_trial {p : ℝ} (hpC : criticalExponent < p)
    (hep : ((541/200) : ℝ) ≤ p) (hpE : p ≤ ((271/100) : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    : ∃ tau mu : ℝ, List.Forall₂ Contains EndpointFinal.Cell541V2.inputs.toList [p,tau,mu] ∧
      cyclicCostPerInput p mu tau = 0 ∧ cyclicCostSlope p mu tau = 0 ∧ mu ≤ sharpReciprocal p := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell541
