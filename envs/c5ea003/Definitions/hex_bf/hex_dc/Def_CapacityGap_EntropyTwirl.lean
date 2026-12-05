-- Prove2me | Definitions.hex_bf.hex_dc.Def_CapacityGap_EntropyTwirl
-- name    : CapacityGap_EntropyTwirl
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:09:54.388594+00:00
-- url     : https://prove2.me/theorems/bfdc6f2f-504f-5f80-ab1a-5f7af012db02
-- title:
--   Strong subadditivity applied to two independent commuting random-unitary erasures
-- statement:
--   Strong subadditivity applied to two independent commuting random-unitary erasures.
--
--   Actual output state of the uniform random-unitary channel.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/EntropyTwirl.lean

import Definitions.hex_3f.hex_7c.Def_CapacityGap_QITState
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Definitions.hex_ee.hex_44.Def_QIT_Information_Entropy_ConditionalEntropyConcavity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic

/-! Strong subadditivity applied to two independent commuting random-unitary erasures. -/
noncomputable section
namespace Nonadditivity.EntropyTwirl
open Entropy Channels QIT
open FlagEntropy (toState toState_entropy)
open scoped Matrix ComplexOrder NNReal
variable {d I J : Type*} [Fintype d] [DecidableEq d]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

 def family {K : Type*} [Fintype K] (p : K → ℝ≥0) (h : ∑ i, p i = 1)
    (s : K → QIT.State d) : QIT.Ensemble K d := ⟨p,h,s⟩



 def uniformWeight (K : Type*) [Fintype K] : K → ℝ≥0 := fun _ => (Fintype.card K : ℝ≥0)⁻¹
 theorem sum_weights (K : Type*) [Fintype K] [Nonempty K] :
    ∑ j, Nonadditivity.EntropyTwirl.uniformWeight K j = 1 := by simp [Nonadditivity.EntropyTwirl.uniformWeight, Fintype.card_ne_zero]

variable [Nonempty I] [Nonempty J]

/-- Actual output state of the uniform random-unitary channel. -/
def twirl {K : Type*} [Fintype K] [Nonempty K] (U : K → unitary (Matrix d d ℂ))
    (ρ : DensityMatrix d) := (KrausChannel.uniformUnitary U).output ρ













end Nonadditivity.EntropyTwirl


