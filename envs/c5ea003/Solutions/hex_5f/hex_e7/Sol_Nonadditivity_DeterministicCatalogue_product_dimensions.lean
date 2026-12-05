-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.product_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:15:10.828607+00:00
-- url     : https://prove2.me/submissions/6ca0de20-af5d-4146-9a9c-4e0c487ae145

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8f.hex_34.Def_CapacityGap_DeterministicChannels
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
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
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

noncomputable section
namespace Nonadditivity.Dilation
open ActualConsequences Channels RegularizedHolevo

/-- Joint input and output dimensions, counting all reported flags. -/
theorem register_dimensions (p m : ℕ) [Fact p.Prime] (hm : Even m) :
    let d := Fin (p^(m/2))
    Fintype.card (d × d) = p^m ∧
      Fintype.card (((Fin m → Bool) × d) × ((Fin m → (ZMod p)ˣ) × d)) =
        (2*p*(p-1))^m := by
  obtain ⟨k, hk⟩ := hm
  have half : m/2 + m/2 = m := by omega
  have quantum : p^(m/2) * p^(m/2) = p^m := by rw [← pow_add, half]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, ZMod.card_units]
  refine ⟨quantum, ?_⟩
  rw [mul_pow, mul_pow, ← quantum]
  ac_rfl



end Nonadditivity.Dilation

end

/-! Ordered products of mask and dilation channels for even catalogue blocks.
The same chosen Weyl realization is used for both members of each pair. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational



variable {p : ℕ} [Fact p.Prime]

namespace WeylBlock


















theorem block_dimensions (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) (l : ℝ)
    (lo : 0 ≤ l) (hi : l ≤ 1) :
    let P := a.mask two l lo hi
    let Q := a.dilation two
    Fintype.card (P.Input × Q.Input) = p ^ a.size ∧
      Fintype.card (P.Output × Q.Output) = (2 * p * (p - 1)) ^ a.size :=
  Dilation.register_dimensions p a.size ⟨a.half, by simp [WeylBlock.size, two_mul]⟩

end WeylBlock













end Nonadditivity.DeterministicCatalogue

end

/-! Ordered products of mask and dilation channels for even catalogue blocks.
The same chosen Weyl realization is used for both members of each pair. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational



variable {p : ℕ} [Fact p.Prime]

namespace Nonadditivity.DeterministicCatalogue.WeylBlock




















end Nonadditivity.DeterministicCatalogue.WeylBlock

theorem solution (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let P := maskProduct xs two l lo hi
    let Q := dilationProduct xs two
    Fintype.card (P.Input × Q.Input) = p ^ (xs.map WeylBlock.size).sum ∧
      Fintype.card (P.Output × Q.Output) = (2 * p * (p - 1)) ^ (xs.map WeylBlock.size).sum := by
  induction xs with
  | nil =>
    change Fintype.card (Unit × Unit) = p ^ 0 ∧ Fintype.card (Unit × Unit) = _ ^ 0
    rw [pow_zero, pow_zero]
    decide
  | cons x xs ih =>
    obtain ⟨hi₁, ho₁⟩ := x.block_dimensions two l lo hi
    obtain ⟨hi₂, ho₂⟩ := ih
    let A := x.mask two l lo hi
    let B := maskProduct xs two l lo hi
    let C := x.dilation two
    let D := dilationProduct xs two
    change Fintype.card ((A.Input × B.Input) × (C.Input × D.Input)) = _ ∧
      Fintype.card ((A.Output × B.Output) × (C.Output × D.Output)) = _
    simp only [List.map_cons, List.sum_cons, pow_add]
    constructor
    · rw [Fintype.card_congr (Equiv.prodProdProdComm A.Input B.Input C.Input D.Input),
        Fintype.card_prod, hi₁, hi₂]
    · rw [Fintype.card_congr (Equiv.prodProdProdComm A.Output B.Output C.Output D.Output),
        Fintype.card_prod, ho₁, ho₂]
