-- Prove2me | Definitions.hex_6f.hex_fa.Def_CapacityGap_CoreCompletion
-- name    : CapacityGap_CoreCompletion
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:29.322296+00:00
-- url     : https://prove2.me/theorems/6ffaa087-6f56-55d7-b81a-bd9bd1a9be4a
-- title:
--   Completing a coordinate mask in one fixed nonsingular alternating form
-- statement:
--   Completing a coordinate mask in one fixed nonsingular alternating form.
--
--   Radical of the restriction, as a subspace of the ambient space. A coordinate which pairs nontrivially with an old radical vector strictly reduces the radical on enlargement. Span of the basis vectors with selected indices.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CoreCompletion.lean

import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Completing a coordinate mask in one fixed nonsingular alternating form. -/
namespace Nonadditivity.CoreCompletion

open Finset Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Radical of the restriction, as a subspace of the ambient space. -/
def radical (B : V →ₗ[K] V →ₗ[K] K) (S : Submodule K V) : Submodule K V where
  carrier := {x | x ∈ S ∧ ∀ y ∈ S, B x y = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨S.add_mem hx hy,fun z hz => by simp [hx' z hz, hy' z hz]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨S.smul_mem c hx,fun z hz => by simp [hx' z hz]⟩

/-- A coordinate which pairs nontrivially with an old radical vector
strictly reduces the radical on enlargement. -/
 theorem enlarge {B : V →ₗ[K] V →ₗ[K] K} (hB : B.IsRefl)
    {S : Submodule K V} {u r : V} (hr : r ∈ radical B S) (hn : B r u ≠ 0) :
    radical B (S ⊔ K ∙ u) < radical B S := by
  let T := S ⊔ K ∙ u
  have hS : S ≤ T := le_sup_left
  have hu : u ∈ T := (le_sup_right : K ∙ u ≤ T) (mem_span_singleton_self u)
  refine lt_of_le_of_ne ?_ ?_
  · rintro x ⟨hx,horth⟩
    obtain ⟨s,hs,w,hw,rfl⟩ := mem_sup.mp hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    have hz := hB _ r (horth r (hS hr.1))
    have hc : c=0 := by
      have : c * B r u = 0 := by simpa [hr.2 s hs] using hz
      exact (mul_eq_zero.mp this).resolve_right hn
    subst c
    simp only [zero_smul, add_zero] at *
    exact ⟨hs,fun y hy => horth y (hS hy)⟩
  · intro he
    have mem' : r ∈ radical B T := he.symm ▸ hr
    exact hn (mem'.2 u hu)

/-- Span of the basis vectors with selected indices. -/
def maskSpan {ι : Type*} (b : Module.Basis ι K V) (s : Finset ι) : Submodule K V :=
  Submodule.span K (b '' (s : Set ι))

 theorem span_insert {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K V)
    (s : Finset ι) (i : ι) : maskSpan b (insert i s) = maskSpan b s ⊔ K ∙ b i := by
  rw [maskSpan, maskSpan, coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Every mask can be enlarged to a nonsingular core by adding at most
the nullity of its restricted form. The ambient form and basis stay fixed
for all masks. -/
theorem completeMask {ι : Type*} [Fintype ι] [DecidableEq ι] [FiniteDimensional K V]
    (b : Module.Basis ι K V) (B : V →ₗ[K] V →ₗ[K] K)
    (hB : B.IsRefl) (hn : B.SeparatingLeft) (s : Finset ι) :
    ∃ t : Finset ι, s ⊆ t ∧ radical B (maskSpan b t) = ⊥ ∧
      t.card ≤ s.card + Module.finrank K (radical B (maskSpan b s)) := by
  classical
  suffices allMasks : ∀ d (a : Finset ι), Module.finrank K (radical B (maskSpan b a)) = d →
      ∃ t : Finset ι, a ⊆ t ∧ radical B (maskSpan b t) = ⊥ ∧ t.card ≤ a.card + d by
    exact allMasks _ s rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha
    by_cases hz : radical B (maskSpan b a) = ⊥
    · exact ⟨a,Subset.rfl,hz,by omega⟩
    obtain ⟨r,hr,hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨i,hi⟩ : ∃ i, B r (b i) ≠ 0 := by
      by_contra! hzero
      have hmap : B r = 0 := b.ext (fun i => hzero i)
      exact hr0 (hn r (by simp [hmap]))
    have hnot : i ∉ a := fun hi' => hi (hr.2 _ (subset_span ⟨i,hi',rfl⟩))
    have plt := Nonadditivity.CoreCompletion.enlarge hB hr hi
    rw [← Nonadditivity.CoreCompletion.span_insert b a i] at plt
    have dec := Submodule.finrank_lt_finrank_of_lt plt
    rw [ha] at dec
    obtain ⟨t,hsub,ht,htcard⟩ := ih _ dec (insert i a) rfl
    refine ⟨t,(subset_insert i a).trans hsub,ht,?_⟩
    rw [card_insert_of_notMem hnot] at htcard
    omega

end Nonadditivity.CoreCompletion


