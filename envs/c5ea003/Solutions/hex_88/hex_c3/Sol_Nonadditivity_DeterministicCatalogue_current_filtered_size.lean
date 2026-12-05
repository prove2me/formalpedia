-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.current_filtered_size
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:16:40.230012+00:00
-- url     : https://prove2.me/submissions/9d0b71b5-82d1-48a4-90b4-e81892cf56d1

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_22.hex_fc.Def_CapacityGap_CatalogueCurrentSites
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
import Theorems.hex_44.hex_f7.Thm_Nonadditivity_DeterministicCatalogue_exceptional_sites

/-! Exact counts in the same finite sets of upper entries as the probability bounds. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]











private def selectedRanks (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop) :
    {k : Fin (count p h) // P (upper p (catalogue p h k))} ≃
    ↥((nonsingular p (2*h)).filter P) :=
  ((rankEquiv p h).subtypeEquiv (p := fun k => P (upper p (catalogue p h k)))
    (q := fun J => P J.val) (fun _ => Iff.rfl)).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun _ => Finset.mem_filter.symm))

private theorem count_filtered_classical (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop) :
    (univ.filter (fun k => P (upper p (catalogue p h k)))).card =
      ((nonsingular p (2*h)).filter P).card := by
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_coe] using Fintype.card_congr (selectedRanks p h P)

theorem count_filtered_ranks (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop)
    [dJ : DecidablePred P] [dk : DecidablePred (fun k => P (upper p (catalogue p h k)))] :
    (univ.filter (fun k => P (upper p (catalogue p h k)))).card = ((nonsingular p (2*h)).filter P).card := by
  let d₁ := fun k => Classical.propDecidable (P (upper p (catalogue p h k)))
  let d₂ := fun J => Classical.propDecidable (P J)
  exact (congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ dk d₁)).trans
    ((count_filtered_classical p h P).trans
      (congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ d₂ dJ)))
















end Nonadditivity.DeterministicCatalogue

end

/-! Identify the good and exceptional coordinates in the fixed, unfiltered catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]









private theorem sum_block_weights (H : ℕ) (w : WeylBlock p → ℕ) :
    ((orderedBlocks p H).map w).sum =
      copies p H * ∑ k : Fin (count p (halfWidth p H)), w ⟨halfWidth p H,catalogue p _ k⟩ +
      paddingPairs p H * w ⟨1,paddingForm p⟩ := by
  simp [orderedBlocks, List.map_flatten, List.sum_flatten, List.sum_replicate, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

private theorem filtered_block_weights {α : Type*} (L : List α) (w : α → ℕ) (P : α → Bool) :
    ((L.filter P).map w).sum = (L.map (fun a => if P a then w a else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases ha : P a <;> simp [ha, ih]















end Nonadditivity.DeterministicCatalogue

end

/-! Identify the good and exceptional coordinates in the fixed, unfiltered catalogue. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]

theorem solution (H : ℕ) (wide : 1 < halfWidth p H) (α l : ℝ) :
    (((orderedBlocks p H).filter (currentBlockBad α l)).map WeylBlock.size).sum = currentExceptional p H α l := by
  let h := halfWidth p H
  have he := exceptional_sites p H (CurrentPasses α l)
  rw [currentExceptional, he, filtered_block_weights, sum_block_weights]
  have hn : h ≠ 1 := ne_of_gt wide
  change copies p H * (∑ k : Fin (count p h), if currentBlockBad α l ⟨h,catalogue p h k⟩ then 2*h else 0) +
    paddingPairs p H*(if currentBlockBad α l ⟨1,paddingForm p⟩ then 2*1 else 0) = _
  simp only [currentBlockBad, decide_eq_true_eq, hn, false_or, true_or, ↓reduceIte, Nat.mul_one]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [count_filtered_ranks p h (fun J => ¬CurrentPasses α l J)]
  dsimp only [h]
  simp only [Nat.cast_id]
  ring
