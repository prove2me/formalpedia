-- Prove2me | solution 1 for Nonadditivity.ChartRecord.retained_expectation
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:11:30.341994+00:00
-- url     : https://prove2.me/submissions/ec555af6-71cf-45d0-abfa-c03cf1bf61cd

import Definitions.hex_53.hex_50.Def_CapacityGap_ChartRecord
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
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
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

/-! Fourier expansion and the conjugation characters in the physical residual chart. -/
noncomputable section
namespace Nonadditivity.ChartFourier
open Finset
open scoped Classical Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

variable (B : LinearMap.BilinForm (ZMod p) V) (X : CoreTensor.Representation B R)
    (U : Submodule (ZMod p) V)





omit [Fintype V] [Fintype M] [DecidableEq M] in
private theorem generator (C : Matrix M M ℂ) (u : U) :
    C ⊗ₖ X.W u.val ∈ Submodule.span ℂ (generators B X U) :=
  Submodule.subset_span ⟨u,C,rfl⟩

omit [Fintype M] [DecidableEq M] in
private theorem expand {x : Matrix (M×R) (M×R) ℂ} (hx : x ∈ Submodule.span ℂ (generators B X U)) :
    ∃ C : U → Matrix M M ℂ, x = ∑ u, C u ⊗ₖ X.W u.val := by
  classical
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v,D,rfl⟩ := h
    refine ⟨fun u => if u=v then D else 0,?_⟩
    rw [sum_eq_single v]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  | zero => exact ⟨fun _ => 0,by simp⟩
  | add a b ha hb ia ib =>
    obtain ⟨C,rfl⟩ := ia
    obtain ⟨D,rfl⟩ := ib
    exact ⟨fun u => C u + D u, by simp [Matrix.add_kronecker,Finset.sum_add_distrib]⟩
  | smul r a ha ia =>
    obtain ⟨C,rfl⟩ := ia
    exact ⟨fun u => r • C u, by simp [Matrix.smul_kronecker,Finset.smul_sum]⟩

private theorem algebra_in_span {x : Matrix (M×R) (M×R) ℂ} (hx : x ∈ algebra B X U) :
    x ∈ Submodule.span ℂ (generators B X U) := by
  let S := Submodule.span ℂ (generators (M:=M) B X U)
  change x ∈ StarAlgebra.adjoin ℂ (generators B X U) at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap a =>
    have one := generator B X U (1 : Matrix M M ℂ) 0
    have hone : (1 : Matrix (M×R) (M×R) ℂ) ∈ S := by simpa [X.zero] using one
    rw [Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem a hone
  | add a b ha hb ia ib => exact S.add_mem ia ib
  | mul a b ha hb ia ib =>
    obtain ⟨C,rfl⟩ := expand B X U ia
    obtain ⟨D,rfl⟩ := expand B X U ib
    rw [Finset.sum_mul]
    apply S.sum_mem
    intro v _
    rw [Finset.mul_sum]
    apply S.sum_mem
    intro w _
    rw [←Matrix.mul_kronecker_mul,X.mul,Matrix.kronecker_smul]
    exact S.smul_mem _ (generator B X U (C v*D w) (v+w))
  | star a ha ia =>
    obtain ⟨C,rfl⟩ := expand B X U ia
    change (∑ w, C w ⊗ₖ X.W w.val)ᴴ ∈ S
    rw [Matrix.conjTranspose_sum]
    apply S.sum_mem
    intro v _
    rw [Matrix.conjTranspose_kronecker,←X.adjoint]
    exact generator B X U (C v)ᴴ (-v)

/-- Every element in the retained algebra expands over the retained labels. -/
theorem expansion_of_mem {A : Matrix (M×R) (M×R) ℂ} (hA : A ∈ algebra B X U) :
    ∃ C : U → Matrix M M ℂ, A = ∑ u, C u ⊗ₖ X.W u.val :=
  expand B X U (algebra_in_span B X U hA)





omit [Fintype V] in
theorem component_character (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    (y w : V) (C : Matrix M M ℂ) :
    ((1:Matrix M M ℂ) ⊗ₖ X.W y) * (C ⊗ₖ X.W w) * ((1:Matrix M M ℂ) ⊗ₖ X.W y)ᴴ =
      ZMod.stdAddChar (B y w) • (C ⊗ₖ X.W w) := by
  rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    conjugate B X ha h₂,Matrix.kronecker_smul]
  simp



end Nonadditivity.ChartFourier

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! The physical Fourier ensemble for a retained Weyl subspace. -/

open Nonadditivity
open Nonadditivity.ChartRecord
open QIT Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} {R M : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype M] [DecidableEq M] [Nonempty M]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)

omit [Nonempty M] [FiniteDimensional (ZMod p) V] [Nonempty R] in

theorem solution (U S : Submodule (ZMod p) V) (hU : U ≤ S) (h₂ : (2:ZMod p)≠0)
    (a P : CMatrix (M×R)) (hP : P ∈ ChartFourier.algebra B X U) :
    (((retained B X ha S).map a)*P).trace = (a*P).trace := by
  obtain ⟨C,hC⟩ := ChartFourier.expansion_of_mem B X U hP
  let Y (y : B.orthogonal S) : unitary (CMatrix (M×R)) := displacement B X ha y.val
  have invariant (y : B.orthogonal S) :
      ((Y y : CMatrix (M×R))*P*(Y y : CMatrix (M×R))ᴴ)=P := by
    rw [hC,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    change ((1:CMatrix M) ⊗ₖ X.W y.val)*(C z ⊗ₖ X.W z.val)*((1:CMatrix M) ⊗ₖ X.W y.val)ᴴ=_
    rw [ChartFourier.component_character B X ha h₂]
    have hz := ha.isRefl _ _ (y.property z.val (hU z.property))
    simp [hz]
  have term (y : B.orthogonal S) :
      (((Y y : CMatrix (M×R))*a*(Y y : CMatrix (M×R))ᴴ)*P).trace=(a*P).trace := by
    have hu : (Y y : CMatrix (M×R))ᴴ*(Y y : CMatrix (M×R))=1 := Unitary.coe_star_mul_self _
    have fixed : (Y y : CMatrix (M×R))ᴴ*P*(Y y : CMatrix (M×R))=P := by
      conv_lhs => arg 1; arg 2; rw [←invariant y]
      simp only [Matrix.mul_assoc,hu,Matrix.mul_one]
      rw [←Matrix.mul_assoc,hu,Matrix.one_mul]
    calc
      _ = ((Y y : CMatrix (M×R))*(a*(Y y : CMatrix (M×R))ᴴ*P)).trace := by simp only [Matrix.mul_assoc]
      _ = ((a*(Y y : CMatrix (M×R))ᴴ*P)*(Y y : CMatrix (M×R))).trace := Matrix.trace_mul_comm _ _
      _ = (a*((Y y : CMatrix (M×R))ᴴ*P*(Y y : CMatrix (M×R)))).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [fixed]
  change (((KrausChannel.uniformUnitary Y).map a)*P).trace=_
  simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,term]
  have hcard : (Fintype.card (B.orthogonal S):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,Complex.ofReal_inv,
    Complex.ofReal_natCast,←mul_assoc,mul_inv_cancel₀ hcard,one_mul]
