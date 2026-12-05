-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Physical.completion_mean
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:15:57.904927+00:00
-- url     : https://prove2.me/submissions/455203e3-1087-4670-8625-c835335eddc0

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_b4.hex_8a.Def_CapacityGap_DeterministicEntropyTrial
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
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
import Mathlib.LinearAlgebra.Matrix.Rank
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

/-! The Fourier record on a list of physical forms, with its own completion
and Schur commutation matrix in each local block. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset RandomForm PhysicalSprinkling BlockGeometry BlockCoordinates ColorGeometry LocalChart
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool






theorem core_at (b : Mask) (j : Fin n) (i : Fin m) :
    coreMask A b (finProdFinEquiv (j,i))=localMask A b j i := by
  simp [coreMask,join]




















section Word
open SchurRectangle
variable (b c : Fin (n*m) → Bool)













end Word
open QIT Entropy Channels SprinkledMask FourierRecord
open scoped MatrixOrder ComplexOrder


namespace Record
variable {A : Fin n → RecoveryFrame p m} {b c : Fin (n*m) → Bool} (R : Record A b c)








end Record







variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]




variable (Y : CoreTensor.Representation (F A) d)






end Nonadditivity.DeterministicEntropy.Physical

end

/-! Masks, query indices, and normalized rates for a Fourier ensemble on a
heterogeneous sequence of blocks. Each block uses its own core completion. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling SprinkledMask RegularMasks
open MaskDerivative Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool




theorem contains (b : Mask) : sites b ⊆ completion A b := by
  intro i hi
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective i
  have h := (A j).contains (sectionMask b j) (a:=i)
  have hit := h (by simpa only [Collision.trueSites,sectionMask,sites,mem_filter,mem_univ,true_and] using hi)
  simpa only [completion,sites,mem_filter,mem_univ,true_and,core_at,localMask,bits,
    decide_eq_true_eq] using hit

theorem completion_card (b : Mask) :
    (completion A b).card = ∑ j, ((A j).C (sectionMask b j)).card := by
  unfold completion sites
  rw [count_blocks]
  simp only [core_at,localMask,bits,decide_eq_true_eq, filter_mem_eq_inter, univ_inter]







namespace Assignment
variable {A} (R : Assignment A)




end Assignment

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)


end Nonadditivity.DeterministicEntropy.Physical

end

/-! Masks, query indices, and normalized rates for a Fourier ensemble on a
heterogeneous sequence of blocks. Each block uses its own core completion. -/

open Nonadditivity
open Nonadditivity.DeterministicEntropy
open Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling SprinkledMask RegularMasks
open MaskDerivative Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool

theorem solution (l : ℝ) :
    mean (NonadditiveMeanCore.added (completion A)) l =
      ∑ j, mean (NonadditiveMeanCore.added (A j).C) l := by
  have point (b : Mask) : NonadditiveMeanCore.added (completion A) b =
      ∑ j, NonadditiveMeanCore.added (A j).C (sectionMask b j) := by
    have card : (Collision.trueSites b).card = ∑ j, (Collision.trueSites (sectionMask b j)).card :=
      count_blocks (fun i => b i=true)
    unfold NonadditiveMeanCore.added
    have inc : Collision.trueSites b ⊆ completion A b := contains A b
    rw [Nat.cast_sub (card_le_card inc), completion_card, card]
    simp_rw [Nat.cast_sub (card_le_card ((A _).contains _))]
    push_cast
    rw [sum_sub_distrib]
  have commute (f : Fin n → Mask → ℝ) :
      mean (fun b => ∑ j, f j b) l = ∑ j, mean (f j) l := by
    simp only [mean, mul_sum]
    rw [sum_comm]
  rw [show NonadditiveMeanCore.added (completion A) =
      (fun b => ∑ j, NonadditiveMeanCore.added (A j).C (sectionMask b j)) from funext point, commute]
  exact sum_congr rfl (fun j _ => BlockAveraging.marginal _ j l)
