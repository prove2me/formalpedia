-- Prove2me | Definitions.hex_36.hex_b4.Def_CapacityGap_DeterministicCatalogueMask
-- name    : CapacityGap_DeterministicCatalogueMask
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:19:37.677218+00:00
-- url     : https://prove2.me/theorems/36b42d61-6360-5e60-bb5d-871ab20105a0
-- title:
--   The mask entropy estimate applied to the actual ordered Kraus product and its powers
-- statement:
--   The mask entropy estimate applied to the actual ordered Kraus product and its powers.
--
--   A single flat mask channel on the tensor Weyl system has exactly the Kraus table of the individual mask channels, including all flags and samples.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicCatalogueMask.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_4a.hex_24.Def_CapacityGap_DeterministicChannelsTable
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

/-! The mask entropy estimate applied to the actual ordered Kraus product and its powers. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo PhysicalSprinkling Entropy Finset
open scoped Matrix ComplexOrder
variable {p m n : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

 def maskOutputs :
    ((Fin (n*m) → Bool) × (Fin n → d)) ≃ (Fin n → (Fin m → Bool) × d) :=
  (((ChartPresentation.reshape Bool n m).prodCongr (Equiv.refl _)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm)

/-- A single flat mask channel on the tensor Weyl system has exactly the
Kraus table of the individual mask channels, including all flags and samples. -/
def maskTable (l : ℝ) (lo : 0≤l) (hi : l≤1) (S : Fin n → System p m d) :
    ProductTable (.ofKraus (Flagged.maskChannel l lo hi (productSystem S).U))
      (fun j => Flagged.maskChannel l lo hi (S j).U) where
  i := Equiv.refl _
  o := Nonadditivity.DeterministicCatalogue.maskOutputs
  k := ChartPresentation.reshape _ n m
  entries k a y := by
    obtain ⟨A,x⟩ := a
    let K := Bool × ZMod p
    let sample (c : K) := (if c.1 then l else 1-l)/(p:ℝ)
    let word (c : K) : ZMod p := if c.1 then 0 else c.2
    let E := ChartPresentation.reshape K n m
    let F := ChartPresentation.reshape Bool n m
    let w j := ∏ i, sample (E k j i)
    have pw : (∏ i, sample (k i)) = ∏ j, w j := by
      rw [← finProdFinEquiv.prod_comp (fun i => sample (k i)), Fintype.prod_prod_type]
      rfl
    have wpos j : 0 ≤ w j := Finset.prod_nonneg (fun i _ => div_nonneg
      (by split <;> linarith) (Nat.cast_nonneg p))
    have ff (j : Fin n) : F (Prod.fst ∘ k) j = Prod.fst ∘ E k j := rfl
    change (Flagged.maskChannel l lo hi (productSystem S).U).kraus k (A,x) y =
      ∏ j, (Flagged.maskChannel l lo hi (S j).U).kraus (E k j) (F A j,x j) (y j)
    simp only [Flagged.maskChannel, Flagged.independentChannel, TensorFlags.flagged_kraus]
    change (if Prod.fst ∘ k = A then (Real.sqrt (∏ i, sample (k i)) : ℂ) *
      (∏ j, ((S j).U (word ∘ E k j) : Matrix d d ℂ) (x j) (y j)) else 0) =
      ∏ j, if Prod.fst ∘ E k j = F A j then (Real.sqrt (w j) : ℂ) *
        ((S j).U (word ∘ E k j) : Matrix d d ℂ) (x j) (y j) else 0
    rw [pw, Real.sqrt_prod _ (fun j _ => wpos j), Complex.ofReal_prod]
    by_cases he : Prod.fst ∘ k = A
    · subst A
      simp only [ff, if_true, prod_mul_distrib]
    · have ffne : ∃ j, Prod.fst ∘ E k j ≠ F A j := by
        by_contra! all
        exact he (F.injective (funext all))
      obtain ⟨j,hj⟩ := ffne
      rw [if_neg he]
      exact (Finset.prod_eq_zero (mem_univ j) (if_neg hj)).symm



end Nonadditivity.DeterministicCatalogue


