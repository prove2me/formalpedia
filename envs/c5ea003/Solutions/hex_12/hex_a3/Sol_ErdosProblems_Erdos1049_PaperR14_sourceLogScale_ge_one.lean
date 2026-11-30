-- Prove2me | solution 1 for ErdosProblems.Erdos1049.PaperR14.sourceLogScale_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T18:43:34.185877+00:00
-- url     : https://prove2.me/submissions/87c7f94f-36fd-490d-a9f3-71edcd46bd48

import Definitions.hex_8f.hex_63.Def_ErdosProblems_Erdos1049_BezoutPluckerJets
import Definitions.hex_78.hex_b1.Def_ErdosProblems_Erdos1049_QBinomialUnitIdentity
import Definitions.hex_a9.hex_c2.Def_ErdosProblems_Erdos1049_ZudilinConeArithmetic
import Definitions.hex_61.hex_02.Def_ErdosProblems_Erdos1049_PaperOmegaIndicatorR7
import Definitions.hex_6c.hex_62.Def_ErdosProblems_Erdos1049_SourcePolynomialR11
import Definitions.hex_26.hex_9a.Def_ErdosProblems_Erdos1049_SourceBClearingR12
import Definitions.hex_9d.hex_2f.Def_ErdosProblems_Erdos1049_PaperAsymptoticsR9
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
import Definitions.hex_f9.hex_3e.Def_ErdosProblems_Erdos1049_SourceHeightRateR14
import Lean.Elab.Tactic.Omega
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Coprime
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace PaperR11
end PaperR11

namespace PaperR12
end PaperR12

namespace PaperR13
end PaperR13

/-!
# Subquadratic coefficient heights of the actual cancelled source pair

Proves the cancelled pair's coefficient heights have zero quadratic log rate.

This file uses the actual `sourceU` and `sourceV`, the all-index coefficient
bound from R13, and the unchanged maximum/l1 height definitions of the papers.
The analytic limit and the degree+1 transport are proved here, not assumed.
The intentionally conservative numerical envelope is 5000*n*(1+log(n+2))^2.
-/

namespace ErdosProblems.Erdos1049.PaperR14
set_option maxHeartbeats 1000000
open Polynomial Finset Filter Asymptotics
open PaperR11 PaperR12 PaperR13
open scoped BigOperators Topology
end ErdosProblems.Erdos1049.PaperR14

set_option maxHeartbeats 1000000
open Polynomial Finset Filter Asymptotics
open PaperR11 PaperR12 PaperR13
open scoped BigOperators Topology
open ErdosProblems in
open ErdosProblems.Erdos1049 in
open ErdosProblems.Erdos1049.PaperR14 in
open ErdosProblems.Erdos1049.PaperR11 in
open ErdosProblems.Erdos1049.PaperR12 in
open ErdosProblems.Erdos1049.PaperR13 in
theorem solution (n : ℕ) : 1 ≤ sourceLogScale n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)
  dsimp [sourceLogScale]
  linarith
