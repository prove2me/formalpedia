-- Prove2me | solution 1 for Nonadditivity.ChartCore.even_nullity
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:50.543204+00:00
-- url     : https://prove2.me/submissions/ce99fe88-fda9-4498-92bd-8c3d6eea25ce

import Definitions.hex_19.hex_fb.Def_CapacityGap_ChartCore
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Nonsingularity of a uniformly chosen alternating form in even dimension. -/
noncomputable section
namespace Nonadditivity.ChartCore

open Finset RandomForm
open scoped Matrix Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
private theorem restrict_nondegenerate {B : V →ₗ[K] V →ₗ[K] K} (hB : B.IsAlt)
    {W : Submodule K V} (hW : IsCompl W (LinearMap.ker B)) :
    (B.domRestrict₁₂ W W).Nondegenerate := by
  have href : (B.domRestrict₁₂ W W).IsRefl :=
    fun x y => hB.isRefl (W.subtype x) (W.subtype y)
  rw [href.nondegenerate_iff_separatingLeft]
  intro ⟨x,hx⟩ hz
  simp only [Submodule.mk_eq_zero]
  have hu : ∀ y ∈ W, B x y = 0 := by simpa [Subtype.forall] using hz
  have hker : x ∈ LinearMap.ker B := by
    ext y
    obtain ⟨u,hu',v,hv,rfl⟩ : ∃ u ∈ W, ∃ v ∈ LinearMap.ker B, u+v=y := by
      rw [← Submodule.mem_sup, hW.sup_eq_top]
      exact Submodule.mem_top
    have hv0 : B v x = 0 := by rw [LinearMap.mem_ker.mp hv]; rfl
    have hv' := hB.isRefl v x hv0
    simp [hu u hu', hv']
  exact Submodule.disjoint_def.mp hW.disjoint x hx hker
















end Nonadditivity.ChartCore

end

/-! Nonsingularity of a uniformly chosen alternating form in even dimension. -/

open Nonadditivity
open Nonadditivity.ChartCore

open Finset RandomForm
open scoped Matrix Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem solution {B : V →ₗ[K] V →ₗ[K] K} (hB : B.IsAlt)
    (h2 : (2:K) ≠ 0) (hV : Even (Module.finrank K V)) : Even (Module.finrank K (LinearMap.ker B)) := by
  classical
  obtain ⟨W,hW⟩ := (LinearMap.ker B).exists_isCompl
  let b := Module.finBasis K W
  let C := B.domRestrict₁₂ W W
  let A := LinearMap.toMatrix₂ b b C
  have hdet : A.det ≠ 0 := (LinearMap.nondegenerate_iff_det_ne_zero b).mp
    (restrict_nondegenerate hB hW.symm)
  have hsk : Aᵀ = -A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix₂_apply]
    change B (b j).val (b i).val = -B (b i).val (b j).val
    exact (hB.neg _ _).symm
  have hdW : Even (Module.finrank K W) := by
    by_contra! hodd
    have ho := Nat.not_even_iff_odd.mp hodd
    have hd : A.det = -A.det := by
      calc
        A.det = Aᵀ.det := (Matrix.det_transpose A).symm
        _ = _ := by rw [hsk, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow, neg_one_mul]
    apply hdet
    have hz : 2*A.det = 0 := by linear_combination hd
    exact (mul_eq_zero.mp hz).resolve_left h2
  have hd := Submodule.finrank_add_eq_of_isCompl hW
  obtain ⟨v,hv⟩ := hV
  obtain ⟨w,hw⟩ := hdW
  exact ⟨v-w, by omega⟩
