-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.chi_tensor_shuffle
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:15:10.758377+00:00
-- url     : https://prove2.me/submissions/31303151-7aac-45cc-b149-81eec2d73aaa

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

namespace Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy
variable {ι ο κ η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ] [Fintype η]
private theorem holevo_eq_of_map_eq (T : KrausChannel ι ο κ) (S : KrausChannel ι ο η)
    (h : ∀ X, T.map X = S.map X) : T.holevo = S.holevo := by
  have ho : T.output = S.output := by
    funext ρ
    apply DensityMatrix.ext
    exact h ρ.matrix
  unfold holevo outputs
  rw [ho]
private theorem holevoBits_eq_of_map_eq (T : KrausChannel ι ο κ) (S : KrausChannel ι ο η)
    (h : ∀ X, T.map X = S.map X) : T.holevoBits = S.holevoBits := by
  rw [holevoBits, T.holevo_eq_of_map_eq S h]; rfl
end Nonadditivity.Channels.KrausChannel

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Channel reindexing and environment-coordinate identities

These are actual finite matrix identities. In particular, complementing a tensor
product and conjugating a complement commute without an assumed entropy law.
-/

noncomputable section

namespace Nonadditivity

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

namespace Entropy

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]





end Entropy

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]















section FourFactorShuffle

variable {i₁ i₂ i₃ i₄ o₁ o₂ o₃ o₄ k₁ k₂ k₃ k₄ : Type*}
variable [Fintype i₁] [DecidableEq i₁] [Fintype i₂] [DecidableEq i₂]
variable [Fintype i₃] [DecidableEq i₃] [Fintype i₄] [DecidableEq i₄]
variable [Fintype o₁] [Fintype o₂] [Fintype o₃] [Fintype o₄]
variable [Fintype k₁] [Fintype k₂] [Fintype k₃] [Fintype k₄]

/-- Regroup four actual channel factors, with the input and output basis
permutations explicit. This applies to arbitrary entangled inputs. -/
theorem tensor_shuffle_map
    (T₁ : Channels.KrausChannel i₁ o₁ k₁) (T₂ : Channels.KrausChannel i₂ o₂ k₂)
    (T₃ : Channels.KrausChannel i₃ o₃ k₃) (T₄ : Channels.KrausChannel i₄ o₄ k₄)
    (X : Matrix ((i₁ × i₂) × (i₃ × i₄)) ((i₁ × i₂) × (i₃ × i₄)) ℂ) :
    ((T₁.tensor T₃).tensor (T₂.tensor T₄)).map
      (Matrix.reindex (Equiv.prodProdProdComm i₁ i₂ i₃ i₄)
        (Equiv.prodProdProdComm i₁ i₂ i₃ i₄) X) =
      Matrix.reindex (Equiv.prodProdProdComm o₁ o₂ o₃ o₄)
        (Equiv.prodProdProdComm o₁ o₂ o₃ o₄)
        (((T₁.tensor T₂).tensor (T₃.tensor T₄)).map X) := by
  rw [← reindex_map ((T₁.tensor T₂).tensor (T₃.tensor T₄))
    (Equiv.prodProdProdComm i₁ i₂ i₃ i₄) (Equiv.prodProdProdComm o₁ o₂ o₃ o₄) X]
  apply map_eq_of_kraus_equiv _ _ (Equiv.prodProdProdComm k₁ k₂ k₃ k₄)
  intro k
  ext a b
  simp [reindex, tensor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.prodProdProdComm]
  ring

end FourFactorShuffle

end Channels.KrausChannel
end Nonadditivity

end

/-! Ordered products of mask and dilation channels for even catalogue blocks.
The same chosen Weyl realization is used for both members of each pair. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational



variable {p : ℕ} [Fact p.Prime]

namespace Nonadditivity.DeterministicCatalogue.WeylBlock




















end Nonadditivity.DeterministicCatalogue.WeylBlock

theorem solution (A B C D : FiniteQuantumChannel) :
    (tensorChannel (tensorChannel A B) (tensorChannel C D)).chi =
      (tensorChannel (tensorChannel A C) (tensorChannel B D)).chi := by
  let T := (A.channel.tensor B.channel).tensor (C.channel.tensor D.channel)
  let S := (A.channel.tensor C.channel).tensor (B.channel.tensor D.channel)
  let ei := Equiv.prodProdProdComm A.Input B.Input C.Input D.Input
  let eo := Equiv.prodProdProdComm A.Output B.Output C.Output D.Output
  change T.holevoBits = S.holevoBits
  rw [← KrausChannel.holevoBits_reindex T ei eo]
  apply KrausChannel.holevoBits_eq_of_map_eq
  intro X
  obtain ⟨Y, rfl⟩ := (Matrix.reindex ei ei).surjective X
  rw [KrausChannel.reindex_map]
  exact (KrausChannel.tensor_shuffle_map A.channel B.channel C.channel D.channel Y).symm
