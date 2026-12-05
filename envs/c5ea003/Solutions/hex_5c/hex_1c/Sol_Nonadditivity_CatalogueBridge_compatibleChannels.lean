-- Prove2me | solution 1 for Nonadditivity.CatalogueBridge.compatibleChannels
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:01.152116+00:00
-- url     : https://prove2.me/submissions/cccc2934-99e4-44a2-886d-d05f1710dc4b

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
import Definitions.hex_9d.hex_15.Def_FlatRepresentation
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
import Theorems.hex_71.hex_f3.Thm_Nonadditivity_CatalogueBridge_flatPair_dual
import Theorems.hex_a5.hex_c6.Thm_Nonadditivity_CatalogueBridge_mask_basis_transfer

noncomputable section
namespace Nonadditivity.CatalogueBridge
open ActualConsequences Operational Channels DeterministicCatalogue Finset
open scoped Matrix Classical
variable {p m n h : ℕ} [Fact p.Prime]
variable {d e : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype e] [DecidableEq e] [Nonempty e]







theorem dilation_basis_transfer (c : Fin n ≃ Fin m) (f : d ≃ e)
    (U : (Fin n → ZMod p) → unitary (Matrix d d ℂ)) (hh : 0 < h) :
    Nonempty (Relabel (.ofKraus (Dilation.partner hh (basisTransfer c f U)))
      (.ofKraus (Dilation.partner hh U))) := by
  let flags := wordEquiv (ZMod p)ˣ c
  let samples := wordEquiv (Fin h) c
  refine ⟨⟨f.symm,flags.prodCongr f.symm,flags.prodCongr samples,?_⟩⟩
  rintro ⟨a,r⟩ ⟨b,i⟩ j
  change (Dilation.partner hh (basisTransfer c f U)).kraus (a,r) (b,i) j =
    (Dilation.partner hh U).kraus (flags a,samples r) (flags b,f.symm i) (f.symm j)
  simp only [Dilation.partner,SubsetCapacity.pairChannel,TensorFlags.flagged_kraus,
    flags.injective.eq_iff,SubsetCapacity.prob,Fintype.card_congr (flags.prodCongr samples)]
  split_ifs <;> rfl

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



include pairEq in
private theorem flat_dual_matches (hn : B.Nondegenerate) (y : Fin m → ZMod p) :
    (DualMask.dual B hn y) ∘ c = flatDual xs (y ∘ c) := by
  let E := wordLinear (p:=p) c
  let z := E.symm (flatDual xs (y ∘ c))
  have h : DualMask.dual B hn y = z := by
    apply (B.toDual hn).injective
    apply LinearMap.ext
    intro w
    change B (DualMask.dual B hn y) w = B z w
    rw [DualMask.pairing, ← pairEq]
    have hz : z ∘ c = flatDual xs (y ∘ c) := E.apply_symm_apply _
    rw [hz,flatPair_dual]
    exact (c.sum_comp (fun i => y i*w i)).symm
  rw [h]
  exact E.apply_symm_apply _





end Nonadditivity.CatalogueBridge

end

open Nonadditivity
open Nonadditivity.CatalogueBridge
open DeterministicCatalogue ActualConsequences CoreTensor Operational
open scoped Matrix Classical
variable {p m : ℕ} [Fact p.Prime]
variable {e : Type} [Fintype e] [DecidableEq e] [Nonempty e]



variable (xs : List (WeylBlock p)) (two : (2:ZMod p) ≠ 0)
variable (c : Fin (coordSize xs) ≃ Fin m) (idx : flatSpace xs ≃ e)
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
variable (pairEq : ∀ x y, flatPair xs (x ∘ c) (y ∘ c) = B x y)

theorem solution (ha : B.IsAlt) (hn : B.Nondegenerate) (l : ℝ) (lo : 0≤l) (hi : l≤1) :
    let X := portableRep xs two c idx B pairEq
    let U := DualMask.displacement B ha hn X
    Nonempty (Relabel (.ofKraus (Flagged.maskChannel l lo hi U)) (maskProduct xs two l lo hi)) ∧
      Nonempty (Relabel (.ofKraus (Dilation.partner (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) U))
        (dilationProduct xs two)) := by
  intro X U
  have eq : U = basisTransfer c idx (flatFamily two xs) := by
    funext y; apply Subtype.ext
    let E := Matrix.reindexAlgEquiv ℂ ℂ idx
    change E (flatW two xs ((-(DualMask.dual B hn y)) ∘ c)) = E (flatFamily two xs (y ∘ c) : Matrix _ _ ℂ)
    rw [flatU_eq]
    apply congrArg E
    apply congrArg (flatW two xs)
    change -(DualMask.dual B hn y ∘ c) = -flatDual xs (y ∘ c)
    rw [flat_dual_matches xs c B pairEq hn y]
  rw [eq]
  refine ⟨⟨Nonadditivity.DeterministicCatalogue.Relabel.trans (Classical.choice (mask_basis_transfer c idx _ l lo hi)) (maskRelabel two l lo hi xs)⟩,?_⟩
  exact ⟨Nonadditivity.DeterministicCatalogue.Relabel.trans (Classical.choice (dilation_basis_transfer c idx _ _)) (dilationRelabel two xs)⟩
