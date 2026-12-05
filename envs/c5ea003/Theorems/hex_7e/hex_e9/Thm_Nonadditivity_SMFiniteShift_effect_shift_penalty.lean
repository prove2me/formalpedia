-- Prove2me | Theorems.hex_7e.hex_e9.Thm_Nonadditivity_SMFiniteShift_effect_shift_penalty
-- name    : Nonadditivity.SMFiniteShift.effect_shift_penalty
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:46:30.657883+00:00
-- url     : https://prove2.me/theorems/7ee9f1c9-e996-5d4e-9640-2ec7ba31eded
-- title:
--   Gibbs interpolation for the positive filter I+cL gives the finite
-- statement:
--   Gibbs interpolation for the positive filter I+cL gives the finite
--   translated-test penalty, including when either state is singular.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteShiftPenalty.lean#L32-L104

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_ad.hex_4d.Def_CapacityGap_SMFiniteShiftRight
import Definitions.hex_49.hex_d6.Def_CapacityGap_SMFiniteShiftSupport
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-! The exponential cost of translating an effect, for arbitrary positive c. -/

open Nonadditivity
open Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.SMFiniteShift.effect_shift_penalty {d : Type*} [Fintype d] [DecidableEq d]
    (a b : DensityMatrix d) (L : Mat d) {K : ℝ}
    (dom : a.matrix ≤ K • b.matrix) (pos : 0 ≤ L) (con : L ≤ 1) (c : ℝ) (hc : 0<c) :
    Real.exp (-relativeEntropy a b-2*(1-(a.matrix*L).trace.re)*Real.log (1+c))-
      (1+2*c)/c^2 ≤ (L*CFC.sqrt b.matrix*L*CFC.sqrt b.matrix).trace.re := by sorry
