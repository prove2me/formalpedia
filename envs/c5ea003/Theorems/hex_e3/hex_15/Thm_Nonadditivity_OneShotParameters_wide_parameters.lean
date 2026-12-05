-- Prove2me | Theorems.hex_e3.hex_15.Thm_Nonadditivity_OneShotParameters_wide_parameters
-- name    : Nonadditivity.OneShotParameters.wide_parameters
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:05:24.023468+00:00
-- url     : https://prove2.me/theorems/e3155f14-6fe4-57f2-9ebb-a7c0c48d1d7b
-- title:
--   Both positivity conditions needed for the field-code dimension follow
-- statement:
--   Both positivity conditions needed for the field-code dimension follow
--   from the manuscript's catalogue parameters.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/OneShotWideParameters.lean#L7-L28

import Definitions.hex_e1.hex_da.Def_CapacityGap_OneShotParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

open Nonadditivity
open Nonadditivity.OneShotParameters

theorem Nonadditivity.OneShotParameters.wide_parameters {p : ℕ} [Fact p.Prime] (q : QualitativeParameters.Bounds p)
    (big : 336 ≤ Real.log (p:ℝ)) :
    let W := QIT.log2 ((p:ℝ)/Nat.sqrt p)
    let g := 1/(2*(p:ℝ))
    0 < W ∧ g/2 ≤ q.l*W := by sorry
