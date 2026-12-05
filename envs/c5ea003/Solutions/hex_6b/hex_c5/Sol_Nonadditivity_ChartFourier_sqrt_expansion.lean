-- Prove2me | solution 1 for Nonadditivity.ChartFourier.sqrt_expansion
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:10:31.490165+00:00
-- url     : https://prove2.me/submissions/a203dcea-68b7-4ce7-a2a5-8e737a919ba9

import Definitions.hex_5f.hex_35.Def_CapacityGap_ChartFourier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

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











end Nonadditivity.ChartFourier

end

/-! Fourier expansion and the conjugation characters in the physical residual chart. -/

open Nonadditivity
open Nonadditivity.ChartFourier
open Finset
open scoped Classical Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

variable (B : LinearMap.BilinForm (ZMod p) V) (X : CoreTensor.Representation B R)
    (U : Submodule (ZMod p) V)

theorem solution [Nonempty R] {b : Matrix (M×R) (M×R) ℂ}
    (hb : b.PosSemidef) (hU : b ∈ algebra B X U) :
    ∃ C : U → Matrix M M ℂ, CFC.sqrt b =
      ∑ u, ((Real.sqrt (Fintype.card R):ℂ)⁻¹) • (C u ⊗ₖ X.W u.val) := by
  let S := algebra (M:=M) B X U
  letI : IsClosed (S : Set (Matrix (M×R) (M×R) ℂ)) := S.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  have hroot : CFC.sqrt b ∈ S := by
    rw [CFC.sqrt_eq_real_sqrt b (Matrix.nonneg_iff_posSemidef.mpr hb)]
    exact cfcₙ_mem (𝕜':=ℂ) Real.sqrt hU
  obtain ⟨D,hD⟩ := expand B X U (algebra_in_span B X U hroot)
  let c : ℂ := Real.sqrt (Fintype.card R)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  refine ⟨fun u => c • D u,?_⟩
  rw [hD]
  apply sum_congr rfl
  intro u _
  change _ = c⁻¹ • ((c • D u) ⊗ₖ X.W u.val)
  rw [Matrix.smul_kronecker,inv_smul_smul₀ hc]
