-- Prove2me | solution 1 for Nonadditivity.PrincipalMinor.unique_completion
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:00.140057+00:00
-- url     : https://prove2.me/submissions/751f47e5-a161-455a-9b56-55441df1c0ff

import Definitions.hex_5a.hex_e9.Def_CapacityGap_PrincipalMinor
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
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Uniform bounds on the nullities of all coordinate restrictions.
A pair of disjoint information sets within a single radical forces a unique
completion of their rectangular cross-block after the other entries are fixed. -/
noncomputable section
namespace Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]









omit [Fintype ι] in
private theorem edge_outside {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    {u v : s} (huv : u.val < v.val)
    (h : ¬((u ∈ a ∧ v ∈ b) ∨ (u ∈ b ∧ v ∈ a))) :
    (⟨(u.val,v.val),huv⟩ : UpperPairs ι) ∉ Set.range (rectangleEdges (Nonadditivity.PrincipalMinor.coord a) (Nonadditivity.PrincipalMinor.coord b) (Nonadditivity.PrincipalMinor.apart hab)) := by
  rintro ⟨⟨i,j⟩, he⟩
  have he' := congrArg Subtype.val he
  dsimp only [rectangleEdges, Function.Embedding.coeFn_mk] at he'
  split_ifs at he' with hz
  · have h₁ : i.val = u := Subtype.ext (congrArg Prod.fst he')
    have h₂ : j.val = v := Subtype.ext (congrArg Prod.snd he')
    exact h (.inl ⟨h₁ ▸ i.property,h₂ ▸ j.property⟩)
  · have h₁ : j.val = u := Subtype.ext (congrArg Prod.fst he')
    have h₂ : i.val = v := Subtype.ext (congrArg Prod.snd he')
    exact h (.inr ⟨h₁ ▸ j.property,h₂ ▸ i.property⟩)











end Nonadditivity.PrincipalMinor

end

/-! Uniform bounds on the nullities of all coordinate restrictions.
A pair of disjoint information sets within a single radical forces a unique
completion of their rectangular cross-block after the other entries are fixed. -/

open Nonadditivity
open Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in

theorem solution {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    {J H : UpperPairs ι → K} (h₂ : (2:K) ≠ 0)
    (hJ : HasPivots J s a b) (hH : HasPivots H s a b)
    (hfree : ∀ e ∉ Set.range (rectangleEdges (Nonadditivity.PrincipalMinor.coord a) (Nonadditivity.PrincipalMinor.coord b) (Nonadditivity.PrincipalMinor.apart hab)), J e = H e) :
    J = H := by
  classical
  have same (u v : s) (h : ¬((u ∈ a ∧ v ∈ b) ∨ (u ∈ b ∧ v ∈ a))) :
      matrix J u.val v.val = matrix H u.val v.val := by
    rcases lt_trichotomy u.val v.val with huv | huv | huv
    · simp [matrix,huv,hfree _ (edge_outside hab huv h)]
    · simp [matrix,huv]
    · have hh : ¬((v ∈ a ∧ u ∈ b) ∨ (v ∈ b ∧ u ∈ a)) := by tauto
      simp [matrix,huv,huv.not_gt,hfree _ (edge_outside hab huv hh)]
  have inside (i : a) (j : b) : matrix J (Nonadditivity.PrincipalMinor.coord a i) (Nonadditivity.PrincipalMinor.coord b j) = matrix H (Nonadditivity.PrincipalMinor.coord a i) (Nonadditivity.PrincipalMinor.coord b j) := by
    obtain ⟨x,hx⟩ := hJ (Pi.single i 1,0)
    obtain ⟨y,hy⟩ := hH (0,Pi.single j 1)
    have hxA (u : a) := congrFun (congrArg Prod.fst hx) u
    have hxB (u : b) := congrFun (congrArg Prod.snd hx) u
    have hyA (u : a) := congrFun (congrArg Prod.fst hy) u
    have hyB (u : b) := congrFun (congrArg Prod.snd hy) u
    have xJ := LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) y.val
    have yH := LinearMap.congr_fun (LinearMap.mem_ker.mp y.property) x.val
    have halt := submatrix_isAlt H (Subtype.val : s → ι) h₂
    have xH := halt.isRefl y.val x.val yH
    have hz : (∑ u, ∑ v, x.val u * (matrix J u.val v.val - matrix H u.val v.val) * y.val v) = 0 := by
      simp only [Matrix.toBilin'_apply, Matrix.submatrix_apply, LinearMap.zero_apply] at xJ xH
      simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,xJ,xH,sub_self]
    have term (u v : s) : x.val u * (matrix J u.val v.val - matrix H u.val v.val) * y.val v =
        if u = i.val then if v=j.val then matrix J (Nonadditivity.PrincipalMinor.coord a i) (Nonadditivity.PrincipalMinor.coord b j) - matrix H (Nonadditivity.PrincipalMinor.coord a i) (Nonadditivity.PrincipalMinor.coord b j)
        else 0 else 0 := by
      by_cases ha : u∈a ∧ v∈b
      · obtain ⟨hu,hv⟩ := ha
        have xx := hxA ⟨u,hu⟩
        have yy := hyB ⟨v,hv⟩
        change x.val u = (Pi.single i 1 : a → K) ⟨u,hu⟩ at xx
        change y.val v = (Pi.single j 1 : b → K) ⟨v,hv⟩ at yy
        rw [xx,yy]
        by_cases hui : u=i.val
        · subst u
          by_cases hvj : v=j.val
          · subst v
            simp [Nonadditivity.PrincipalMinor.coord]
          · have hj' : (⟨v,hv⟩:b) ≠ j := fun h => hvj (congrArg Subtype.val h)
            simp [hvj,hj']
        · have hi' : (⟨u,hu⟩:a) ≠ i := fun h => hui (congrArg Subtype.val h)
          simp [hui,hi']
      · have hn : u ≠ i.val ∨ v ≠ j.val := by
          by_contra! h
          exact ha ⟨h.1 ▸ i.property,h.2 ▸ j.property⟩
        by_cases hb : u∈b ∧ v∈a
        · have hu := hxB ⟨u,hb.1⟩
          change x.val u = 0 at hu
          rcases hn with hn|hn <;> simp [hu,hn]
        · have he := same u v (by tauto)
          rcases hn with hn|hn <;> simp [he,hn]
    simp_rw [term] at hz
    simpa using sub_eq_zero.mp (by simpa using hz :
      matrix J (coord a i) (coord b j) - matrix H (coord a i) (coord b j) = 0)
  funext e
  by_cases he : e ∈ Set.range (rectangleEdges (Nonadditivity.PrincipalMinor.coord a) (Nonadditivity.PrincipalMinor.coord b) (Nonadditivity.PrincipalMinor.apart hab))
  · obtain ⟨⟨i,j⟩,rfl⟩ := he
    have hv := inside i j
    by_cases hh : Nonadditivity.PrincipalMinor.coord a i < Nonadditivity.PrincipalMinor.coord b j
    · simpa [rectangleEdges,hh,matrix] using hv
    · have hh' := lt_of_le_of_ne (le_of_not_gt hh) (Nonadditivity.PrincipalMinor.apart hab i j).symm
      simpa [rectangleEdges,hh,hh',matrix] using hv
  · exact hfree e he
