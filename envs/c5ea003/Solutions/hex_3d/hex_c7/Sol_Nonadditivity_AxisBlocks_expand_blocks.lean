-- Prove2me | solution 1 for Nonadditivity.AxisBlocks.expand_blocks
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:10:46.354727+00:00
-- url     : https://prove2.me/submissions/068dea00-a0b2-48d7-8a1f-41ad733ef44f

import Definitions.hex_53.hex_50.Def_CapacityGap_ChartRecord
import Definitions.hex_47.hex_25.Def_CapacityGap_MaskWindow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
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
import Theorems.hex_b7.hex_0e.Thm_Nonadditivity_AxisSpectrum_eigen

namespace Nonadditivity.FineWindow
end Nonadditivity.FineWindow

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









end Nonadditivity.ChartFourier

end

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/
noncomputable section
namespace Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)





private theorem sum_char (k : ZMod p) :
    ∑ j : ZMod p, ZMod.stdAddChar (k*j) = if k=0 then (p:ℂ) else 0 := by
  by_cases h : k=0
  · simp [h]
  · rw [if_neg h]
    let ψ := ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft k)
    change ∑ j : ZMod p, ψ j=0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    apply ZMod.injective_stdAddChar
    have he : ψ 1=1 := by simp [hz]
    simpa [ψ] using he







/-- The spectral projections sum to identity, also on a multiple-copy
realization of the cyclic Weyl action. -/
theorem sum_projection : ∑ x, projection B X v x=1 := by
  unfold projection
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h (j x : ZMod p) : -x*j=(-j)*x := by ring
  simp only [coeff,h,←Finset.mul_sum,sum_char,neg_eq_zero,mul_ite,mul_zero,ite_smul,zero_smul]
  simp [X.zero,(Fact.out : p.Prime).ne_zero]











end Nonadditivity.AxisSpectrum

end

/-! The physical matched-window effect on a single residual coordinate is a
family of positive binary memory effects with a common operator packing bound. -/
noncomputable section
namespace Nonadditivity.AxisBlocks
open QIT Channels Entropy CoreTensor AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)



omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem sum_kron {I : Type*} [Fintype I] (C : I → CMatrix M) (D : CMatrix R) :
    (∑ i,C i) ⊗ₖ D = ∑ i,C i ⊗ₖ D := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [Matrix.sum_apply,Finset.sum_mul]

omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem kron_sum {I : Type*} [Fintype I] (C : CMatrix M) (D : I → CMatrix R) :
    C ⊗ₖ (∑ i,D i) = ∑ i,C ⊗ₖ D i := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [Matrix.sum_apply,Finset.mul_sum]













end Nonadditivity.AxisBlocks

end

/-! The physical matched-window effect on a single residual coordinate is a
family of positive binary memory effects with a common operator packing bound. -/

open Nonadditivity
open Nonadditivity.AxisBlocks
open QIT Channels Entropy CoreTensor AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)
include ha

omit [FiniteDimensional (ZMod p) V] [Nonempty R] in


theorem solution (hv : v ≠ 0) (P : CMatrix (M×R))
    (hP : P ∈ ChartFourier.algebra B X (Submodule.span (ZMod p) {v})) :
    ∃ E : ZMod p → CMatrix M, P = ∑ x,E x ⊗ₖ projection B X v x := by
  let U := Submodule.span (ZMod p) {v}
  obtain ⟨A,eA⟩ := ChartFourier.expansion_of_mem B X U hP
  let f := LinearEquiv.toSpanNonzeroSingleton (ZMod p) V v hv
  let C (j : ZMod p) := A (f j)
  let D := projection B X v
  let E (x : ZMod p) := ∑ j, ZMod.stdAddChar (x*j) • C j
  have he (j : ZMod p) : X.W (j • v)=∑ x,ZMod.stdAddChar (x*j) • D x := by
    calc
      _ = X.W (j • v)*(∑ x,D x) := by rw [sum_projection B X v,Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_sum,D,eigen B X ha v]
  refine ⟨E,?_⟩
  rw [eA,←f.toEquiv.sum_comp (fun u => A u ⊗ₖ X.W u.val)]
  change (∑ j,C j ⊗ₖ X.W (j • v))=∑ x,(∑ j,ZMod.stdAddChar (x*j) • C j) ⊗ₖ D x
  simp only [he,kron_sum,sum_kron,Matrix.kronecker_smul,Matrix.smul_kronecker]
  rw [Finset.sum_comm]
