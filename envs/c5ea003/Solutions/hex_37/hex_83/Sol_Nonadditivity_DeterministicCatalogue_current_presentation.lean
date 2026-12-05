-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.current_presentation
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:17:52.340348+00:00
-- url     : https://prove2.me/submissions/f1bdf8bf-7543-417d-8acc-9f366c306dde

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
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
import Theorems.hex_88.hex_c3.Thm_Nonadditivity_DeterministicCatalogue_current_filtered_size

/-! Identify the good and exceptional coordinates in the fixed, unfiltered catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]







theorem current_partition (p H : ℕ) [Fact p.Prime] (α l : ℝ) :
    currentKept p H α l + currentExceptional p H α l = 2*H := by
  simpa [currentKept,currentExceptional] using card_filter_add_card_filter_not (s:=univ)
    (sitePasses p H (CurrentPasses α l))







private theorem uniform_wide_list {h : ℕ} {P : WeylBlock p → Prop} (xs : List (WeylBlock p))
    (hu : ∀ a ∈ xs, a.half = h ∧ P a) :
    ∃ (n : ℕ) (A : Fin n → Form (ZMod p) (2*h)),
      xs = List.ofFn (fun j => ⟨h,A j⟩) ∧ ∀ j, P ⟨h,A j⟩ := by
  induction xs with
  | nil => exact ⟨0, Fin.elim0, rfl, fun j => j.elim0⟩
  | cons a xs ih =>
    obtain ⟨t,A⟩ := a
    obtain ⟨ht,ok⟩ := hu ⟨t,A⟩ List.mem_cons_self
    change t = h at ht
    subst t
    obtain ⟨n,T,he,ok'⟩ := ih (fun x hx => hu _ (List.mem_cons_of_mem _ hx))
    refine ⟨n+1, Fin.cons A T, ?_, Fin.cases ok (fun j => ok' j)⟩
    rw [List.ofFn_succ, he]
    rfl

private theorem sum_current_partition (xs : List (WeylBlock p)) (bad : WeylBlock p → Bool) :
    ((xs.filter (fun a => !bad a)).map WeylBlock.size).sum +
      ((xs.filter bad).map WeylBlock.size).sum = (xs.map WeylBlock.size).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases he : bad a <;> simp [he] <;> omega









end Nonadditivity.DeterministicCatalogue

end

/-! Identify the good and exceptional coordinates in the fixed, unfiltered catalogue. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]

theorem solution (H : ℕ) (wide : 1 < halfWidth p H) (α l : ℝ) :
    let h := halfWidth p H
    let kept := (orderedBlocks p H).filter (fun a => !currentBlockBad α l a)
    ∃ (n : ℕ) (A : Fin n → Form (ZMod p) (2*h)),
      kept = List.ofFn (fun j => ⟨h,A j⟩) ∧
      (∀ j, CurrentPasses α l (upper p (A j))) ∧ n*(2*h) = currentKept p H α l := by
  intro h kept
  have uniform (a : WeylBlock p) (ha : a ∈ kept) : a.half = h ∧ CurrentPasses α l (upper p a.form) := by
    refine ⟨?_, by
      have passing := (List.mem_filter.mp ha).2
      by_contra fail
      simp [currentBlockBad,fail] at passing⟩
    have mem := (List.mem_filter.mp ha).1
    have pass := (List.mem_filter.mp ha).2
    simp only [orderedBlocks, List.mem_append, List.mem_flatten, List.mem_replicate] at mem
    rcases mem with ⟨s,⟨_,rfl⟩,hs⟩ | ⟨_,rfl⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      rfl
    · simp [currentBlockBad] at pass
  obtain ⟨n,A,he,ok⟩ := uniform_wide_list kept uniform
  refine ⟨n,A,he,ok,?_⟩
  have count := sum_current_partition (orderedBlocks p H) (currentBlockBad α l)
  rw [current_filtered_size H wide α l, ordered_size] at count
  change (kept.map WeylBlock.size).sum + _ = _ at count
  rw [he] at count
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, WeylBlock.size, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at count
  have all := current_partition p H α l
  omega
