-- Prove2me | Theorems.hex_f8.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_mixed_floor_knot_strict
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor.mixed_floor_knot_strict
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:38:26.36578+00:00
-- url     : https://prove2.me/theorems/f896c1cf-519e-57e3-80b7-5ee7a45af691
-- title:
--   mixed_floor_knot_strict
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.MainFloor.mixed_floor_knot_strict.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainFloorMixedSupport.lean; Git blob 82ab57d87d0144a66da99dcc0290b122f31df3b3; source SHA-256 07f77c57bfd95244eb84c6e2ec1c83291e27d2f74ab2f33a94097f49bf86f5f3; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_7f.hex_63.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFunctional
import Definitions.hex_0b.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorMixture
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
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
import Theorems.hex_48.hex_e2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_FloorParameters_functional_checked_support
import Theorems.hex_50.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_FloorParameters_functional_eq_ddd
import Theorems.hex_48.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_finite_strict_weighted_bounds
import Theorems.hex_64.hex_6a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_fee_shape
import Theorems.hex_31.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_floor_functional
import Theorems.hex_48.hex_dc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_target
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow
/-- This is a support bound for every complete vertex row; finite checks are actual proof arguments. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor.mixed_floor_knot_strict {ι : Type*} [Fintype ι]
    (P : ι → FloorParameters) (rows : ι → Row) (xyz : Fin 3 → ℚ)
    (sameXYZ : ∀ v,(P v).xyz=xyz) (k : Fin 5)
    (hbind : ∀ v,(P v).check k (rows v)=true) (hcheck : ∀ v,(rows v).check=true)
    (w : ι → ℝ) (bar : Fin 3 → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((P v).point j:ℝ))=bar j) (y : ℕ → ℕ → ℝ)
    (hY : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ y i j ∧ y i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    dddFloorFunctional bar (fun i => (xyz i:ℝ)) (∑ v,w v*((P v).d:ℝ))
      (∑ v,w v*((P v).e:ℝ)) (∑ v,w v*((P v).f:ℝ))
      (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ)
      ((mainKnotFee floorKnotG k:ℝ)*dddFeeShape bar (fun i => (xyz i:ℝ)))
      (fun i j => y i.val j.val) <
      (2-(curveKnotL k:ℝ))*(∑ j,bar j)+(curveKnotL k:ℝ)+
        (∑ v,w v*((P v).e:ℝ))+(∑ v,w v*((P v).f:ℝ)) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
