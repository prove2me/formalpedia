-- Prove2me | Definitions.hex_4a.hex_24.Def_CapacityGap_DeterministicChannelsTable
-- name    : CapacityGap_DeterministicChannelsTable
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:19:05.508055+00:00
-- url     : https://prove2.me/theorems/4a242966-2a2b-5957-9c0f-5e119de9c9d2
-- title:
--   Kraus basis permutations for ordered lists and their positive tensor powers
-- statement:
--   Kraus basis permutations for ordered lists and their positive tensor powers.
--
--   Entries of an actual Kraus channel in the tensor product bases of its local channels, whose Kraus matrices may vary from slot to slot. The block table for a tensor power repeats the same ordered list in each use.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicChannelsTable.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_11.hex_74.Def_CapacityGap_DeterministicChannelsDilation
import Definitions.hex_dd.hex_9b.Def_CapacityGap_DeterministicChannelsPartition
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
import Mathlib.Data.List.OfFn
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

/-! Kraus basis permutations for ordered lists and their positive tensor powers. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo

variable {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] {n : ℕ}

/-- Entries of an actual Kraus channel in the tensor product bases of its
local channels, whose Kraus matrices may vary from slot to slot. -/
structure ProductTable (T : FiniteQuantumChannel) (C : Fin n → KrausChannel I O K) where
  i : T.Input ≃ (Fin n → I)
  o : T.Output ≃ (Fin n → O)
  k : T.Environment ≃ (Fin n → K)
  entries : ∀ u a b, T.channel.kraus u a b =
    ∏ j, (C j).kraus (k u j) (o a j) (i b j)







 def expandBasis {B A : Type} (e : B ≃ (Fin n → A)) (r : ℕ) :
    PositiveTensorIndex B r ≃ (Fin ((r+1)*n) → A) :=
  ((TensorFlags.tuple B r).trans (Equiv.piCongrRight fun _ => e)).trans
    (ChartPresentation.reshape A (r+1) n).symm

/-- The block table for a tensor power repeats the same ordered list in each use. -/
def ProductTable.power {T : FiniteQuantumChannel} {C : Fin n → KrausChannel I O K}
    (t : ProductTable T C) (r : ℕ) :
    ProductTable (blockChannel T r) (fun j : Fin ((r+1)*n) => C (finProdFinEquiv.symm j).2) where
  i := Nonadditivity.DeterministicCatalogue.expandBasis t.i r
  o := Nonadditivity.DeterministicCatalogue.expandBasis t.o r
  k := Nonadditivity.DeterministicCatalogue.expandBasis t.k r
  entries u a b := by
    change (positiveTensorPower T.channel r).kraus u a b = _
    rw [TensorFlags.tensor_kraus]
    simp_rw [t.entries]
    let f := fun j : Fin ((r+1)*n) => (C (finProdFinEquiv.symm j).2).kraus
      ((Nonadditivity.DeterministicCatalogue.expandBasis t.k r) u j) ((Nonadditivity.DeterministicCatalogue.expandBasis t.o r) a j) ((Nonadditivity.DeterministicCatalogue.expandBasis t.i r) b j)
    change _ = ∏ j, f j
    rw [← finProdFinEquiv.prod_comp f, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro u₀ _
    apply Finset.prod_congr rfl
    intro j _
    let z := finProdFinEquiv (u₀,j)
    change _ = (C (finProdFinEquiv.symm z).2).kraus
      (t.k (TensorFlags.tuple _ r u (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)
      (t.o (TensorFlags.tuple _ r a (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)
      (t.i (TensorFlags.tuple _ r b (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)
    rw [show finProdFinEquiv.symm z = (u₀,j) from finProdFinEquiv.symm_apply_apply _]

def tableRelabel {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] {C : Fin n → KrausChannel I O K}
    {S T : FiniteQuantumChannel} (t : ProductTable S C) (s : ProductTable T C) : Relabel S T where
  i := t.i.trans s.i.symm
  o := t.o.trans s.o.symm
  k := t.k.trans s.k.symm
  entries u a b := by
    rw [t.entries, s.entries]
    simp

end Nonadditivity.DeterministicCatalogue


