-- Prove2me | Theorems.hex_33.hex_0b.Thm_ErdosProblems_Erdos1049_PaperCompleteR21_rational_base_measure_uniform
-- name    : ErdosProblems.Erdos1049.PaperCompleteR21.rational_base_measure_uniform
-- status  : Open
-- author  : @willcook
-- created : 2026-09-30T18:18:45.033713+00:00
-- url     : https://prove2.me/theorems/330bfbef-75ff-4be2-9f6d-40f2c28f1746
-- title:
--   A power-uniform irrationality-exponent bound in the contour region
-- statement:
--   For coprime natural numbers 0 < b < a, every positive natural r, and t=log(b)/log(a)<theta=C0/C1, the irrationality exponent of F((a/b)^r) is at most (1-t)/(theta-t). The exponent is the supremum of real nu admitting infinitely many reduced approximations |x-p/q|<q^(-nu) with q>0. The numerical bound is independent of r; no uniform approximation-error constant is claimed.
-- source:
--   Pinned Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/c93c2e4dd86a2e317e0cb650ea244fee1afd59c2/ErdosProblems/Erdos1049/PaperCompleteR21/RationalBaseThreshold.lean#L189-L202
--   Paper exposition and prior-art bibliography: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/1049/erdos-1049-rational-base-lambert.tex#L1252-L1257
--   Correspondence: Erdős #1049 formal source; the rational-base Lambert-series method follows Zudilin, without a novelty or universal rational-base claim.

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
import Definitions.hex_df.hex_dc.Def_ErdosProblems_Erdos1049_QuadraticMeasureR10
import Definitions.hex_47.hex_f3.Def_ErdosProblems_Erdos1049_IrrationalityExponentR11
import Definitions.hex_2a.hex_42.Def_ErdosProblems_Erdos1049_MeasureConstantsR10
import Definitions.hex_3a.hex_94.Def_ErdosProblems_Erdos1049_PaperR17_SourceConsumers
import Definitions.hex_3d.hex_9d.Def_ErdosProblems_Erdos1049_PaperCompleteR21_RationalBaseThreshold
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

/-!
# Erdős #1049: the rational-base threshold in its paper form

Paper restatements of

* `res:rational-base-threshold` / `long1049:res:region` (the rational-base
  region, stated with the paper's hypothesis `b^μ < a` and with the paper's
  "equivalently" `b^μ < a ↔ log b / log a < θ*` proved, not assumed);
* `long1049:res:31over4` (the base `31/4`, its powers, and the two displayed
  chains `1/2 - 1/π² < log 4 / log 31 < 81/200 < θ*` and `4^μ < 31 < 4^{μ_BV}`
  with `μ_BV = 2π²/(π²-2)`);
* `cor:rational-base-measure` / `long1049:cor:rational-base-measure`
  (the irrationality measure uniform over powers).

Nothing here assumes an external theorem: the supplier comes from
`PaperR17.SourceConsumers`, which is itself proved in the tree.

The truncated decimal displays printed in those environments
(`θ* = 0.40568302138406054…`, `μ = 2.4649786835749750…`,
`log 4 / log 31 = 0.4036981731641997…`, `4^μ = 30.483515…`,
`4^{μ_BV} = 32.369642…`, `μ_BV = 2.508284761994…`,
`1/2 - 1/π² = 0.3986788163576622…`) are NOT proved here; only the bracketing
inequalities below are.
-/


open ErdosProblems.Erdos1049
open ErdosProblems.Erdos1049.PaperR7
open ErdosProblems.Erdos1049.PaperR10
open ErdosProblems.Erdos1049.PaperR11

/-! ## A real-power comparison used twice -/





/-! ## The constants `θ*` and `μ` -/













/-! ## The rational-base region -/







/-! ## The base `31/4` -/





















/-! ## The irrationality measure, uniform over powers -/

open ErdosProblems.Erdos1049.PaperCompleteR21

theorem ErdosProblems.Erdos1049.PaperCompleteR21.rational_base_measure_uniform (a b r : ℕ) (hb : 0 < b) (hab : b < a)
    (_hcop : Nat.Coprime a b) (hr : 0 < r)
    (hθ : Real.log (b : ℝ) / Real.log (a : ℝ) < zudilinContour) :
    irrationalityExponent (paperLambert (((a : ℝ) / b) ^ r)) ≤
      (1 - Real.log (b : ℝ) / Real.log (a : ℝ)) /
        (zudilinContour - Real.log (b : ℝ) / Real.log (a : ℝ)) := by sorry
