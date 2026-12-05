-- Prove2me | solution 1 for Nonadditivity.CatalogueBridge.cataloguePhysicalPair
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:00.881955+00:00
-- url     : https://prove2.me/submissions/c3466558-1549-4c97-a6bc-8c4be912897b

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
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
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Theorems.hex_9f.hex_16.Thm_Nonadditivity_CatalogueBridge_BinaryWeyl_schedule_ambient
import Theorems.hex_5c.hex_1c.Thm_Nonadditivity_CatalogueBridge_compatibleChannels

noncomputable section
namespace Nonadditivity.CatalogueBridge
open ActualConsequences Operational Channels Finset
open scoped Matrix Classical Kronecker
variable {p k n h : ℕ} [Fact p.Prime]
variable {d e : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype e] [DecidableEq e] [Nonempty e]









open DeterministicCatalogue













































private theorem flat_card_cons (a : WeylBlock p) (xs : List (WeylBlock p)) :
    Fintype.card (flatSpace (a::xs)) = p^(a.size/2) * Fintype.card (flatSpace xs) := by
  let e : flatSpace (a::xs) ≃ Fin (p^(a.size/2)) × flatSpace xs := Equiv.refl _
  exact (Fintype.card_congr e).trans (by simp)

theorem flat_dim (xs : List (WeylBlock p)) : Fintype.card (flatSpace xs) =
    p^((xs.map WeylBlock.half).sum) := by
  induction xs with
  | nil =>
    change Fintype.card Unit = _
    simp
  | cons a xs ih =>
    rw [flat_card_cons, ih]
    simp [WeylBlock.size,pow_add]




end Nonadditivity.CatalogueBridge

end

noncomputable section
namespace Nonadditivity.CatalogueBridge
open DeterministicCatalogue ActualConsequences CoreTensor Operational
open scoped Matrix Classical
variable {p m : ℕ} [Fact p.Prime]
variable {e : Type} [Fintype e] [DecidableEq e] [Nonempty e]



variable (xs : List (WeylBlock p)) (two : (2:ZMod p) ≠ 0)
variable (c : Fin (coordSize xs) ≃ Fin m) (idx : flatSpace xs ≃ e)
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
variable (pairEq : ∀ x y, flatPair xs (x ∘ c) (y ∘ c) = B x y)







theorem catalogueHilbertCard (p H : ℕ) [Fact p.Prime] :
    Fintype.card (flatSpace (orderedBlocks p H)) = p^((2*H)/2) := by
  have evenSize (ys : List (WeylBlock p)) : coordSize ys = 2*(ys.map WeylBlock.half).sum := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      change a.size + coordSize ys = 2*(a.half+_)
      rw [ih, Nat.mul_add]; rfl
  have h := evenSize (orderedBlocks p H)
  rw [show coordSize (orderedBlocks p H) = 2*H from ordered_size p H] at h
  rw [flat_dim]; congr 1; omega

end Nonadditivity.CatalogueBridge

end

namespace Nonadditivity.CatalogueBridge
open DeterministicCatalogue BinaryWeyl
open scoped Classical Matrix

theorem flatPair_schedule {p : ℕ} [Fact p.Prime] (xs : List (WeylBlock p))
    (x y : Fin (coordSize xs) → ZMod p) :
    flatPair xs x y = scheduleForm xs x y := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a.bilinear _ _ + flatPair xs _ _ = a.bilinear _ _ + scheduleForm xs _ _
    rw [ih]
    rfl

theorem flatPair_ambient (p H : ℕ) [Fact p.Prime] (x y : Fin (2*H) → ZMod p) :
    flatPair (orderedBlocks p H) (x ∘ Fin.cast (ordered_size p H)) (y ∘ Fin.cast (ordered_size p H)) =
      ∑ i, ∑ j, x i * (ambient p H).val i j * y j := by
  rw [flatPair_schedule, schedule_ambient, Matrix.toBilin'_apply]

end Nonadditivity.CatalogueBridge

open Nonadditivity
open Nonadditivity.CatalogueBridge
open ActualConsequences DeterministicCatalogue CoreTensor
open scoped Matrix Classical

theorem solution (p H : ℕ) [Fact p.Prime] (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let B := (DeterministicCatalogue.ambient p H).val.toBilin'
    let d := Fin (p^((2*H)/2))
    ∃ (ha : B.IsAlt) (hn : B.Nondegenerate) (X : Representation B d),
      let U := DualMask.displacement B ha hn X
      Nonempty (Relabel (.ofKraus (Flagged.maskChannel l lo hi U))
        (maskProduct (orderedBlocks p H) two l lo hi)) ∧
      Nonempty (Relabel (.ofKraus (Dilation.partner (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) U))
        (dilationProduct (orderedBlocks p H) two)) := by
  intro B d
  let xs := orderedBlocks p H
  let c := finCongr (ordered_size p H)
  let idx : flatSpace xs ≃ d := Fintype.equivFinOfCardEq (catalogueHilbertCard p H)
  have pairEq (x y : Fin (2*H) → ZMod p) :
      flatPair xs (x ∘ c) (y ∘ c) = B x y :=
    (flatPair_ambient p H x y).trans (Matrix.toBilin'_apply _ _ _).symm
  let J := DeterministicCatalogue.ambient p H
  have ha : B.IsAlt := by
    simpa only [matrix_upper] using ChartCore.matrix_isAlt (upper p J) two
  have hn : B.Nondegenerate :=
    Matrix.nondegenerate_toBilin'_iff.mpr (Matrix.nondegenerate_of_det_ne_zero J.property.2)
  refine ⟨ha, hn, portableRep xs two c idx B pairEq, ?_⟩
  exact compatibleChannels xs two c idx B pairEq ha hn l lo hi
