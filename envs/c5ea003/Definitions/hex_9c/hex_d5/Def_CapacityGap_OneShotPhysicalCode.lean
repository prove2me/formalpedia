-- Prove2me | Definitions.hex_9c.hex_d5.Def_CapacityGap_OneShotPhysicalCode
-- name    : CapacityGap_OneShotPhysicalCode
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:16:59.501409+00:00
-- url     : https://prove2.me/theorems/9cd558b7-0f2c-533f-9f43-71b3c6119692
-- title:
--   From the flagged Bell law to a maximal-error code for an actual
-- statement:
--   From the flagged Bell law to a maximal-error code for an actual
--   one-use basis measurement. The decoder takes the physical outcome,
--   including both classical records, and reports a message or an erasure.
--
--   A classical code obtained by restricting an actual quantum encoding and postprocessing its measurement outcomes.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/OneShotPhysicalCode.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_33.hex_94.Def_CapacityGap_OneShotConcentration
import Definitions.hex_69.hex_ab.Def_CapacityGap_OneShotLinearCode
import Definitions.hex_30.hex_f0.Def_CapacityGap_OneShotReadout
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic

/-! From the flagged Bell law to a maximal-error code for an actual
one-use basis measurement. The decoder takes the physical outcome,
including both classical records, and reports a message or an erasure. -/
noncomputable section
namespace Nonadditivity.OneShot
open DeterministicCatalogue ActualConsequences Operational Dilation
open scoped Classical Matrix

/-- A classical code obtained by restricting an actual quantum encoding and
postprocessing its measurement outcomes. -/
structure PhysicalCode {T : FiniteQuantumChannel} (s : BasisReadout T) (M : Type) where
  encode : M → s.Message
  decide : s.Outcome → Option M



variable {p m : ℕ} [Fact p.Prime]

 def compatible (f : BellFlags p m) : Finset (Word p m) :=
  BellReadout.noiseSupport (bellErrors (Nat.sqrt_le_self p) f.2) f.1

 theorem compatible_nonempty (f : BellFlags p m) : (Nonadditivity.OneShot.compatible f).Nonempty := by
  apply Fintype.piFinset_nonempty.mpr
  intro i
  split
  · apply Finset.card_pos.mp
    simpa [bellErrors] using Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  · exact Finset.univ_nonempty

 theorem compatible_fraction (f : BellFlags p m) :
    ((Nonadditivity.OneShot.compatible f).card : ℝ) / (p : ℝ)^m = ((Nat.sqrt p : ℝ) / p) ^ retained f.1 := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Nonadditivity.OneShot.compatible, BellReadout.noiseSupport, Fintype.card_piFinset, Nat.cast_prod]
  have denom : (p : ℝ)^m = ∏ _i : Fin m, (p : ℝ) := by simp
  rw [denom, ← Finset.prod_div_distrib]
  calc
    _ = ∏ i, if f.1 i then (Nat.sqrt p : ℝ) / p else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      cases f.1 i <;> simp [bellErrors, hp]
    _ = _ := by rw [← Finset.prod_filter]; simp [retained, div_pow]

 def mass (l : ℝ) (f : BellFlags p m) (z : Word p m) : ℝ :=
  BellReadout.maskMass l f.1 * SubsetCapacity.prob _ f.2 * Bell.uniformOn (Nonadditivity.OneShot.compatible f) z

 theorem sum_mass (l : ℝ) (f : BellFlags p m) :
    ∑ z, Nonadditivity.OneShot.mass l f z = BellReadout.maskMass l f.1 * SubsetCapacity.prob _ f.2 := by
  simp [Nonadditivity.OneShot.mass, ← Finset.mul_sum, Bell.uniform_sums_one _ (Nonadditivity.OneShot.compatible_nonempty f)]



end Nonadditivity.OneShot


