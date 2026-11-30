-- Prove2me | solution 1 for ErdosProblems.Erdos1049.PaperR16.actual_pairWidth_rateR16
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T21:52:04.431777+00:00
-- url     : https://prove2.me/submissions/f6a533ee-c235-4714-8775-01f4b495d952

import Definitions.hex_8f.hex_63.Def_ErdosProblems_Erdos1049_BezoutPluckerJets
import Definitions.hex_78.hex_b1.Def_ErdosProblems_Erdos1049_QBinomialUnitIdentity
import Definitions.hex_20.hex_65.Def_ErdosProblems_Erdos1049_FiniteResidueInterpolationR14
import Definitions.hex_93.hex_18.Def_ErdosProblems_Erdos1049_ZudilinHeightRegion
import Definitions.hex_75.hex_4e.Def_ErdosProblems_Erdos1049_RationalBaseContour
import Definitions.hex_a9.hex_c2.Def_ErdosProblems_Erdos1049_ZudilinConeArithmetic
import Definitions.hex_db.hex_86.Def_ErdosProblems_Erdos1049_PaperLinearFormsR7
import Definitions.hex_61.hex_02.Def_ErdosProblems_Erdos1049_PaperOmegaIndicatorR7
import Definitions.hex_ba.hex_1d.Def_ErdosProblems_Erdos1049_QProductBoundsR10
import Definitions.hex_6c.hex_62.Def_ErdosProblems_Erdos1049_SourcePolynomialR11
import Definitions.hex_26.hex_9a.Def_ErdosProblems_Erdos1049_SourceBClearingR12
import Definitions.hex_8e.hex_18.Def_ErdosProblems_Erdos1049_LambertSourceSummationR14
import Definitions.hex_76.hex_f4.Def_ErdosProblems_Erdos1049_ReciprocalPochhammerR14
import Definitions.hex_60.hex_7d.Def_ErdosProblems_Erdos1049_ActualSourceResiduesR14
import Definitions.hex_9d.hex_2f.Def_ErdosProblems_Erdos1049_PaperAsymptoticsR9
import Definitions.hex_84.hex_b1.Def_ErdosProblems_Erdos1049_SourcePositiveHBoundsR10
import Definitions.hex_79.hex_7f.Def_ErdosProblems_Erdos1049_ActualSourceAnalyticIdentityR14
import Definitions.hex_7f.hex_a9.Def_ErdosProblems_Erdos1049_GaussianDegreeR12
import Definitions.hex_4f.hex_8b.Def_ErdosProblems_Erdos1049_PaperShortCapR9
import Definitions.hex_ee.hex_26.Def_ErdosProblems_Erdos1049_SourceFiniteTransformR12
import Definitions.hex_98.hex_8f.Def_ErdosProblems_Erdos1049_SourceHomogeneousR12
import Definitions.hex_2e.hex_c5.Def_ErdosProblems_Erdos1049_RootUnityLocalCancellationR13
import Definitions.hex_c1.hex_04.Def_ErdosProblems_Erdos1049_SourceBMonomialR12
import Definitions.hex_00.hex_c3.Def_ErdosProblems_Erdos1049_SourceBTopDegreeR13
import Definitions.hex_d3.hex_31.Def_ErdosProblems_Erdos1049_SourceRootCarriesR13
import Definitions.hex_79.hex_28.Def_ErdosProblems_Erdos1049_SourceRootBlocksR13
import Definitions.hex_80.hex_9a.Def_ErdosProblems_Erdos1049_SourceOmegaCancellationR13
import Definitions.hex_64.hex_8e.Def_ErdosProblems_Erdos1049_ActualAGrowthR14
import Definitions.hex_38.hex_63.Def_ErdosProblems_Erdos1049_G02ArithmeticR16
import Definitions.hex_f9.hex_3e.Def_ErdosProblems_Erdos1049_SourceHeightRateR14
import Definitions.hex_21.hex_01.Def_ErdosProblems_Erdos1049_WeightedFloorBlocksR12
import Definitions.hex_19.hex_b0.Def_ErdosProblems_Erdos1049_G02WeightedBlocksR16
import Definitions.hex_12.hex_5d.Def_ErdosProblems_Erdos1049_G02CyclotomicR16
import Definitions.hex_d9.hex_de.Def_ErdosProblems_Erdos1049_G02SourceRatesR16
import Theorems.hex_34.hex_68.Thm_ErdosProblems_Erdos1049_PaperR16_QuadRateR16_congr_eventually
import Theorems.hex_8e.hex_d1.Thm_ErdosProblems_Erdos1049_PaperR16_actual_U_degree_rateR16
import Theorems.hex_5f.hex_2e.Thm_ErdosProblems_Erdos1049_PaperR16_actual_pairWidth_identityR16
import Lean.Elab.Tactic.Omega
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Coprime
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace PaperR10
end PaperR10

namespace PaperR11
end PaperR11

namespace PaperR12
end PaperR12

namespace PaperR13
end PaperR13

namespace PaperR14
end PaperR14

namespace PaperR9
end PaperR9

/-!
# G02 literal source-rate assembly

Every endpoint below specialises the actual R11/R13 U,V and R9 remainder.
No totient, cyclotomic, degree, or remainder rate is a hypothesis of the
final source theorem. Proves exact quadratic rates of U, V, A and the remainder.
This is not a construction of a new common-width four-jet family.
-/

namespace ErdosProblems.Erdos1049.PaperR16
open Polynomial Finset Filter Asymptotics
open PaperR9 PaperR10 PaperR11 PaperR12 PaperR13 PaperR14
open scoped BigOperators Topology
set_option maxHeartbeats 3000000
end ErdosProblems.Erdos1049.PaperR16

open Polynomial Finset Filter Asymptotics
open PaperR9 PaperR10 PaperR11 PaperR12 PaperR13 PaperR14
open scoped BigOperators Topology
set_option maxHeartbeats 3000000
open ErdosProblems in
open ErdosProblems.Erdos1049 in
open ErdosProblems.Erdos1049.PaperR16 in
open ErdosProblems.Erdos1049.PaperR10 in
open ErdosProblems.Erdos1049.PaperR11 in
open ErdosProblems.Erdos1049.PaperR12 in
open ErdosProblems.Erdos1049.PaperR13 in
open ErdosProblems.Erdos1049.PaperR14 in
open ErdosProblems.Erdos1049.PaperR9 in
theorem solution :
    QuadRateR16 (fun n => (pairWidth sourceU sourceV n : ℝ)) sourceDeltaR16 := by
  apply actual_U_degree_rateR16.congr_eventually
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [actual_pairWidth_identityR16 n hn]
