-- Prove2me | Definitions.hex_e0.hex_86.Def_MetricVoting_Upstream_QuasiKernel
-- name    : MetricVoting_Upstream_QuasiKernel
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:17.560482+00:00
-- url     : https://prove2.me/theorems/e0865f48-8449-53d6-b039-d11b3e1615c1
-- title:
--   Quasi-kernels of finite directed relations
-- statement:
--   Every finite directed graph has a quasi-kernel.  The proof below is the
--   elementary strong-induction argument and works for an arbitrary binary
--   relation; loops are ignored by the independence predicate.

import Mathlib.Data.Finset.Card

/-!
# Quasi-kernels of finite directed relations

Every finite directed graph has a quasi-kernel.  The proof below is the
elementary strong-induction argument and works for an arbitrary binary
relation; loops are ignored by the independence predicate.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

noncomputable section

universe v

/-- No directed edge joins two distinct members of `S`, in either ordered
direction. -/
def IsDirectedIndependent {C : Type v} (edge : C → C → Prop)
    (S : Finset C) : Prop :=
  ∀ {a}, a ∈ S → ∀ {b}, b ∈ S → a ≠ b → ¬ edge a b

/-- A vertex belongs to `S`, or is reached from `S` by one or two directed
edges. -/
def ReachedWithinTwo {C : Type v} (edge : C → C → Prop)
    (S : Finset C) (x : C) : Prop :=
  x ∈ S ∨
    ∃ u ∈ S, edge u x ∨ ∃ w, edge u w ∧ edge w x

/-- A quasi-kernel relative to an ambient finite vertex set. -/
def IsQuasiKernelOn {C : Type v} (edge : C → C → Prop)
    (U S : Finset C) : Prop :=
  S ⊆ U ∧ IsDirectedIndependent edge S ∧
    ∀ x ∈ U, ReachedWithinTwo edge S x

/-- A quasi-kernel of a finite type. -/
def IsQuasiKernel {C : Type v} [Fintype C]
    (edge : C → C → Prop) (S : Finset C) : Prop :=
  IsDirectedIndependent edge S ∧
    ∀ x : C, ReachedWithinTwo edge S x

theorem reachedWithinTwo_mono {C : Type v} {edge : C → C → Prop}
    {S T : Finset C} (hST : S ⊆ T) {x : C}
    (hx : ReachedWithinTwo edge S x) : ReachedWithinTwo edge T x := by
  rcases hx with hxS | ⟨u, huS, hux | ⟨w, huw, hwx⟩⟩
  · exact Or.inl (hST hxS)
  · exact Or.inr ⟨u, hST huS, Or.inl hux⟩
  · exact Or.inr ⟨u, hST huS, Or.inr ⟨w, huw, hwx⟩⟩

/-- Every finite induced subgraph has a quasi-kernel contained in its vertex
set and dominating that set within two outgoing edges. -/
theorem exists_quasiKernelOn {C : Type v} (edge : C → C → Prop)
    (U : Finset C) :
    ∃ S : Finset C, IsQuasiKernelOn edge U S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
      by_cases hU : U = ∅
      · subst U
        exact ⟨∅, by simp [IsQuasiKernelOn, IsDirectedIndependent]⟩
      · obtain ⟨v, hvU⟩ := Finset.nonempty_iff_ne_empty.mpr hU
        let remaining : Finset C :=
          U.filter fun x ↦ x ≠ v ∧ ¬ edge v x
        have hremaining_subset : remaining ⊆ U := by
          intro x hx
          exact (Finset.mem_filter.mp hx).1
        have hv_not_remaining : v ∉ remaining := by
          simp [remaining]
        have hremaining_ssubset : remaining ⊂ U := by
          exact Finset.ssubset_iff_subset_ne.mpr
            ⟨hremaining_subset, fun heq ↦ hv_not_remaining (heq.symm ▸ hvU)⟩
        obtain ⟨Q, hQU, hQind, hQreach⟩ := ih remaining hremaining_ssubset
        by_cases hQv : ∃ q ∈ Q, edge q v
        · obtain ⟨q, hqQ, hqv⟩ := hQv
          refine ⟨Q, hQU.trans hremaining_subset, hQind, ?_⟩
          intro x hxU
          by_cases hxRemaining : x ∈ remaining
          · exact hQreach x hxRemaining
          · have hxCases : x = v ∨ edge v x := by
              have hxFilter : ¬ (x ≠ v ∧ ¬ edge v x) := by
                intro hx
                exact hxRemaining (Finset.mem_filter.mpr ⟨hxU, hx⟩)
              by_cases hxv : x = v
              · exact Or.inl hxv
              · exact Or.inr (Classical.byContradiction fun hnot ↦
                  hxFilter ⟨hxv, hnot⟩)
            rcases hxCases with rfl | hvx
            · exact Or.inr ⟨q, hqQ, Or.inl hqv⟩
            · exact Or.inr ⟨q, hqQ, Or.inr ⟨v, hqv, hvx⟩⟩
        · let S : Finset C := insert v Q
          have hvQ : v ∉ Q := by
            intro hvQ
            exact hv_not_remaining (hQU hvQ)
          have hSU : S ⊆ U := by
            intro x hxS
            rw [Finset.mem_insert] at hxS
            rcases hxS with rfl | hxQ
            · exact hvU
            · exact hremaining_subset (hQU hxQ)
          have hSind : IsDirectedIndependent edge S := by
            intro a haS b hbS hab
            rw [Finset.mem_insert] at haS hbS
            rcases haS with rfl | haQ
            · rcases hbS with rfl | hbQ
              · exact (hab rfl).elim
              · exact (Finset.mem_filter.mp (hQU hbQ)).2.2
            · rcases hbS with rfl | hbQ
              · intro hav
                exact hQv ⟨a, haQ, hav⟩
              · exact hQind haQ hbQ hab
          refine ⟨S, hSU, hSind, ?_⟩
          intro x hxU
          by_cases hxRemaining : x ∈ remaining
          · exact reachedWithinTwo_mono (Finset.subset_insert v Q)
              (hQreach x hxRemaining)
          · have hxCases : x = v ∨ edge v x := by
              have hxFilter : ¬ (x ≠ v ∧ ¬ edge v x) := by
                intro hx
                exact hxRemaining (Finset.mem_filter.mpr ⟨hxU, hx⟩)
              by_cases hxv : x = v
              · exact Or.inl hxv
              · exact Or.inr (Classical.byContradiction fun hnot ↦
                  hxFilter ⟨hxv, hnot⟩)
            rcases hxCases with hxv | hvx
            · exact Or.inl (by
                rw [hxv]
                exact Finset.mem_insert_self v Q)
            · exact Or.inr ⟨v, Finset.mem_insert_self v Q, Or.inl hvx⟩

/-- Every finite directed relation admits a quasi-kernel. -/
theorem exists_quasiKernel {C : Type v} [Fintype C]
    (edge : C → C → Prop) :
    ∃ S : Finset C, IsQuasiKernel edge S := by
  classical
  obtain ⟨S, _hSU, hSind, hreach⟩ :=
    exists_quasiKernelOn edge (Finset.univ : Finset C)
  exact ⟨S, hSind, fun x ↦ hreach x (Finset.mem_univ x)⟩

end

end MetricVoting.Upstream


