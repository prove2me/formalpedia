-- Prove2me | Definitions.hex_11.hex_74.Def_CapacityGap_DeterministicChannelsDilation
-- name    : CapacityGap_DeterministicChannelsDilation
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:18:41.122302+00:00
-- url     : https://prove2.me/theorems/1174d83f-8f00-4774-beb5-a7a7726f6ec7
-- title:
--   Dilation-channel upper bound for heterogeneous Weyl blocks
-- statement:
--   Dilation-channel upper bound for heterogeneous Weyl blocks.
--
--   The product Weyl system, with independent local commutation forms and the usual coordinate-wise dual displacement and phase action.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicChannelsDilation.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8f.hex_34.Def_CapacityGap_DeterministicChannels
import Definitions.hex_0a.hex_07.Def_CapacityGap_DeterministicEntropyMoment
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

/-! Dilation-channel upper bound for heterogeneous Weyl blocks. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset PhysicalSprinkling BlockCoordinates
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

omit [Fintype d] in
theorem tensor_one : Moment.blockTensor (fun _ : Fin n => (1 : Matrix d d ℂ)) = 1 := by
  classical
  ext a b
  simp only [Moment.blockTensor, Matrix.of_apply, Matrix.one_apply, prod_ite_zero]
  by_cases e : a = b
  · simp [e]
  · obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by simpa [funext_iff] using e
    simpa [e] using (show ∃ x, ¬a x = b x from ⟨j,hj⟩)

omit [DecidableEq d] [Fintype d] in
theorem tensor_adjoint (A : Fin n → Matrix d d ℂ) :
    (Moment.blockTensor A)ᴴ = Moment.blockTensor (fun i => (A i)ᴴ) := by
  ext i j
  simp [Moment.blockTensor, Matrix.conjTranspose_apply]

omit [DecidableEq d] [Fintype d] in
theorem tensor_scaled (c : Fin n → ℂ) (A : Fin n → Matrix d d ℂ) :
    Moment.blockTensor (fun i => c i • A i) = (∏ i, c i) • Moment.blockTensor A := by
  ext x y
  simp [Moment.blockTensor, Finset.prod_mul_distrib]

omit [DecidableEq d] in
theorem tensor_trace (A : Fin n → Matrix d d ℂ) :
    (Moment.blockTensor A).trace = ∏ i, (A i).trace := by
  simp only [Moment.blockTensor, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.prod_sum]

 def blockUnitary (U : Fin n → unitary (Matrix d d ℂ)) :
    unitary (Matrix (Fin n → d) (Fin n → d) ℂ) :=
  ⟨Moment.blockTensor (fun i => (U i).val), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, tensor_adjoint, BlockWeyl.tensor_mul]
    simpa only [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self] using
      (tensor_one (n := n) (d := d))⟩

theorem character_sum (v : Fin n → ZMod p) :
    ∏ i, ZMod.stdAddChar (v i) = ZMod.stdAddChar (∑ i, v i) := by
  have h (s : Finset (Fin n)) :
      ∏ i ∈ s, ZMod.stdAddChar (v i) = ZMod.stdAddChar (∑ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, AddChar.map_add_eq_mul]
  exact h univ

/-- The product Weyl system, with independent local commutation forms and
the usual coordinate-wise dual displacement and phase action. -/
def productSystem (S : Fin n → System p m d) : System p (n*m) (Fin n → d) where
  U y := Nonadditivity.DeterministicCatalogue.blockUnitary (fun i => (S i).U (blocks n m y i))
  W v := Moment.blockTensor (fun i => (S i).W (blocks n m v i))
  card := by
    by_cases hz : n = 0
    · simp [hz]
    · have hd := (S ⟨0, by omega⟩).card
      rw [Fintype.card_congr (blocks (p := p) n m).toEquiv]
      simp only [Fintype.card_fun, Fintype.card_fin] at hd ⊢
      rw [hd, ← pow_mul, ← pow_mul, Nat.mul_comm]
  orth v w := by
    rw [tensor_adjoint, BlockWeyl.tensor_mul, tensor_trace]
    simp_rw [fun i => (S i).orth]
    by_cases hvw : v = w
    · simp [hvw]
    · obtain ⟨j,hj⟩ : ∃ j, blocks n m v j ≠ blocks n m w j := by
        by_contra! q
        exact hvw ((blocks n m).injective (funext q))
      rw [if_neg hvw]
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  conj y v := by
    change (Moment.blockTensor _)ᴴ * Moment.blockTensor _ * Moment.blockTensor _ = _
    rw [tensor_adjoint, BlockWeyl.tensor_mul, BlockWeyl.tensor_mul]
    simp_rw [fun i => (S i).conj]
    rw [tensor_scaled, character_sum, SprinklingChart.dot_blocks]
  mul y z := by
    choose c hc heq using fun i => (S i).mul (blocks n m y i) (blocks n m z i)
    refine ⟨∏ i, c i, by simp [map_prod, hc], ?_⟩
    change Moment.blockTensor _ * Moment.blockTensor _ = _
    rw [BlockWeyl.tensor_mul]
    simp_rw [heq]
    rw [tensor_scaled]
    rfl



end Nonadditivity.DeterministicCatalogue


