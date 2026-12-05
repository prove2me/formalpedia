-- Prove2me | solution 1 for Nonadditivity.WeylEquivalence.equivalent
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:58.716258+00:00
-- url     : https://prove2.me/submissions/83f4e118-ff1f-4bda-b359-03e777ff28c2

import Definitions.hex_1b.hex_01.Def_CapacityGap_WeylBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! Trace orthogonality and spanning of the physical Weyl matrices. -/
noncomputable section
namespace Nonadditivity.WeylBasis
open Finset
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {V d : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d]

variable (B : LinearMap.BilinForm (ZMod p) V) (W : V → Matrix d d ℂ)
    (ha : B.IsAlt)
    (hm : ∀ v w, W v * W w = ZMod.stdAddChar (B v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v)=(W v)ᴴ)
    (htr : ∀ v, (W v).trace = if v=0 then (Fintype.card d : ℂ) else 0)





include ha hm hadj htr in
/-- Orthogonality proves independence, with no rank assumption beyond a nonempty register. -/
theorem independent : LinearIndependent ℂ W := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc v
  have h := congrArg (fun M : Matrix d d ℂ => ((W v)ᴴ * M).trace) hc
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,orthogonal B W ha hm hadj htr,Matrix.trace_zero,mul_ite,mul_zero] at h
  simpa using h

include ha hm hadj htr in
/-- A physical realization with |V|=d² is a basis of the entire matrix algebra. -/
theorem spans (hdim : Fintype.card V=Fintype.card d*Fintype.card d) :
    Submodule.span ℂ (Set.range W)=⊤ := by
  apply (independent B W ha hm hadj htr).span_eq_top_of_card_eq_finrank
  simpa [Module.finrank_matrix] using hdim

end Nonadditivity.WeylBasis

end

/-! Unitary equivalence of two physical realizations with the same Weyl law. -/

open Nonadditivity
open Finset
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {V d e : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype e] [DecidableEq e] [Nonempty e]

theorem solution (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt)
    (W : V → Matrix d d ℂ) (Y : V → Matrix e e ℂ)
    (hz : W 0 = 1) (hz' : Y 0=1)
    (hm : ∀ v w, W v * W w = ZMod.stdAddChar (B v w/2) • W (v+w))
    (hm' : ∀ v w, Y v * Y w = ZMod.stdAddChar (B v w/2) • Y (v+w))
    (haW : ∀ v, W (-v)=(W v)ᴴ) (haY : ∀ v, Y (-v)=(Y v)ᴴ)
    (ht : ∀ v, (W v).trace = if v=0 then (Fintype.card d:ℂ) else 0)
    (ht' : ∀ v, (Y v).trace = if v=0 then (Fintype.card e:ℂ) else 0)
    (hd : Fintype.card V = Fintype.card d*Fintype.card d)
    (he : Fintype.card V = Fintype.card e*Fintype.card e) :
    ∃ F : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix e e ℂ, ∀ v, F (W v) = Y v := by
  classical
  let b := basisOfLinearIndependentOfCardEqFinrank (WeylBasis.independent B W ha hm haW ht)
    (by simpa [Module.finrank_matrix] using hd)
  let c := basisOfLinearIndependentOfCardEqFinrank (WeylBasis.independent B Y ha hm' haY ht')
    (by simpa [Module.finrank_matrix] using he)
  let f := b.equiv c (Equiv.refl V)
  have map (v : V) : f (W v)=Y v := by
    have hb : (b : V → Matrix d d ℂ) = W := coe_basisOfLinearIndependentOfCardEqFinrank ..
    have hc : (c : V → Matrix e e ℂ) = Y := coe_basisOfLinearIndependentOfCardEqFinrank ..
    have direct : f (b v) = c v := by simp only [f,Module.Basis.equiv_apply,Equiv.refl_apply]
    exact (congrArg f (congrFun hb v).symm).trans (direct.trans (congrFun hc v))
  have mem (x : Matrix d d ℂ) : x ∈ Submodule.span ℂ (Set.range W) := by
    rw [WeylBasis.spans B W ha hm haW ht hd]
    exact Submodule.mem_top
  have right (v : V) (y : Matrix d d ℂ) : f (W v*y) = Y v * f y := by
    induction mem y using Submodule.span_induction with
    | mem y h =>
      obtain ⟨w,rfl⟩ := h
      rw [hm,map_smul,map,map,hm']
    | zero => simp
    | add x y hx hy ix iy => simp [mul_add,ix,iy]
    | smul r y hy iy => simp [iy]
  have mult (x y : Matrix d d ℂ) : f (x*y) = f x * f y := by
    induction mem x using Submodule.span_induction with
    | mem x h => obtain ⟨v,rfl⟩ := h; rw [map,right]
    | zero => simp
    | add x z hx hz ix iz => simp [add_mul,ix,iz]
    | smul r x hx ix => simp [ix]
  have star' (x : Matrix d d ℂ) : f (star x) = star (f x) := by
    induction mem x using Submodule.span_induction with
    | mem x h => obtain ⟨v,rfl⟩ := h; change f ((W v)ᴴ) = (f (W v))ᴴ; rw [←haW,map,map,haY]
    | zero => simp
    | add x y hx hy ix iy => simp [ix,iy]
    | smul r x hx ix => simp [star_smul,ix]
  let g := AlgEquiv.ofLinearEquiv f (hz ▸ (map 0).trans hz') mult
  exact ⟨{ g with map_smul' := f.map_smul, map_star' := star' },map⟩
