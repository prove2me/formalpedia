-- Prove2me | solution 1 for QuasiKernelBounds.liftAfterDeletion
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-09T01:53:40.877994+00:00
-- url     : https://prove2.me/submissions/cf3a1377-0429-4efd-86e5-17444984a1a7

import Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
@[simp] theorem mem_closedOut (D : Digraph V) (S : Finset V) (y : V) :
    y ∈ closedOut D S ↔ y ∈ S ∨ ∃ x ∈ S, D.Arc x y := by
  classical
  simp [closedOut]

omit [DecidableEq V] in
theorem subset_closedOut (D : Digraph V) (S : Finset V) : S ⊆ closedOut D S :=
  fun _ hx => (mem_closedOut D S _).mpr (Or.inl hx)

omit [DecidableEq V] in
theorem closedOut_mono (D : Digraph V) {S T : Finset V} (hST : S ⊆ T) :
    closedOut D S ⊆ closedOut D T := by
  intro y hy
  rw [mem_closedOut] at hy ⊢
  exact hy.imp (fun h => hST h) (fun ⟨x, hx, hxy⟩ => ⟨x, hST hx, hxy⟩)

abbrev subtypeEmbedding (P : V → Prop) : Subtype P ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem closedOut_induce_map (D : Digraph V) (P : Set V) [DecidablePred (· ∈ P)]
    (T : Finset P) :
    (closedOut (D.induce P) T).map (subtypeEmbedding (· ∈ P)) ⊆
      closedOut D (T.map (subtypeEmbedding (· ∈ P))) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  rcases (mem_closedOut _ _ _).mp hz with hz | ⟨x,hx,hxz⟩
  · exact subset_closedOut _ _ (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
  · exact (mem_closedOut _ _ _).mpr (Or.inr ⟨x, Finset.mem_map.mpr ⟨x,hx,rfl⟩, hxz⟩)

theorem liftQuasiKernel (D : Digraph V) (I : Finset V)
    (hI : D.IsIndependent (I : Set V)) (T : Finset {x : V // x ∉ closedOut D I})
    (hT : OutwardQuasiKernel (D.induce {x | x ∉ closedOut D I}) T) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Q ∧ I ⊆ closedOut D Q := by
  let R : Set V := {x | x ∉ closedOut D I}
  let emb := subtypeEmbedding (· ∈ R)
  let U := T.map emb
  let Q := U ∪ (I \ closedOut D U)
  have hU : U ⊆ Q := Finset.subset_union_left
  have hUI (x : V) (hx : x ∈ U) : x ∉ closedOut D I := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    exact z.property
  have hCover : I ⊆ closedOut D Q := by
    intro x hx
    by_cases h : x ∈ closedOut D U
    · exact closedOut_mono _ hU h
    · exact subset_closedOut _ _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
  have hi : D.IsIndependent (Q : Set V) := by
    intro x y hx hy hxy
    change x ∈ Q at hx
    change y ∈ Q at hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact hT.1 ha hb hxy
    · exact (Finset.mem_sdiff.mp hy).2 ((mem_closedOut _ _ _).mpr (Or.inr ⟨x,hx,hxy⟩))
    · exact hUI y hy ((mem_closedOut _ _ _).mpr (Or.inr ⟨x,(Finset.mem_sdiff.mp hx).1,hxy⟩))
    · exact hI (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  refine ⟨Q, ⟨hi, fun y => ?_⟩, hU, hCover⟩
  by_cases hy : y ∈ closedOut D I
  · exact closedOut_mono D hCover hy
  · let z : R := ⟨y,hy⟩
    have hz := hT.2 z
    have h1 := closedOut_induce_map D R (closedOut (D.induce R) T)
      (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
    have h2 := closedOut_induce_map D R T
    exact closedOut_mono D (h2.trans (closedOut_mono D hU)) h1

/-- Spiro's deletion lemma, with its exact published finite-vertex statement. -/
theorem liftAfterDeletion (n : ℕ) (D : Digraph (Fin n)) (I : Finset (Fin n))
    (hI : D.IsIndependent (I : Set (Fin n)))
    (T : Finset {x : Fin n // x ∉ closedOut D I})
    (hT : OutwardQuasiKernel (D.induce {x | x ∉ closedOut D I}) T) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Q ∧ I ⊆ closedOut D Q :=
  liftQuasiKernel D I hI T hT

theorem complement_closedOut_card (D : Digraph V) (I : Finset V) :
    Fintype.card {x : V // x ∉ closedOut D I} = (closedOut D I)ᶜ.card := by
  exact Fintype.card_of_subtype _ (fun x => Finset.mem_compl)

theorem existsOutwardQuasiKernel (D : Digraph V) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ E : Digraph W, ∃ Q : Finset W, OutwardQuasiKernel E Q from h _ V rfl D
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hn E
    by_cases hW : Nonempty W
    · obtain ⟨x⟩ := hW
      let I : Finset W := {x}
      have hIndependent : E.IsIndependent (I : Set W) := by
        intro a b ha hb
        have hax : a = x := Finset.mem_singleton.mp ha
        have hbx : b = x := Finset.mem_singleton.mp hb
        rw [hax,hbx]
        exact E.loopless x
      let R := {y : W // y ∉ closedOut E I}
      have hR : Fintype.card R < n := by
        rw [← hn, complement_closedOut_card]
        exact (Finset.card_compl_lt_iff_nonempty _).mpr ⟨x, subset_closedOut _ _ (by simp [I])⟩
      obtain ⟨T,hT⟩ := ih _ hR R rfl (E.induce {y | y ∉ closedOut E I})
      obtain ⟨Q,hQ,_,_⟩ := liftQuasiKernel E I hIndependent T hT
      exact ⟨Q,hQ⟩
    · letI : IsEmpty W := not_nonempty_iff.mp hW
      exact ⟨∅, (fun {x} => isEmptyElim x), isEmptyElim⟩

/-- Delete reverse topological singleton pivots and lift the resulting quasi-kernel. -/
theorem acyclic_covered (D : Digraph V) (S : Finset V) (hS : InducedAcyclic D S) :
    ∃ Q, OutwardQuasiKernel D Q ∧ S ⊆ closedOut D Q := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W],
      ∀ (E : Digraph W) (A : Finset W), A.card = n → InducedAcyclic E A →
        ∃ Q, OutwardQuasiKernel E Q ∧ A ⊆ closedOut E Q from h _ V D S rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ E A hCard hA
    by_cases hAne : A.Nonempty
    · obtain ⟨rank,hRank⟩ := hA
      obtain ⟨v,hv,hMax⟩ := A.exists_max_image rank hAne
      let I : Finset W := {v}
      let R : Set W := {y | y ∉ closedOut E I}
      let emb := subtypeEmbedding (· ∈ R)
      let rest : Finset R := Finset.univ.filter (fun y => y.val ∈ A.erase v)
      have hRest (y : W) (hy : y ∈ A.erase v) : y ∈ R := by
        intro hOut
        rcases (mem_closedOut _ _ _).mp hOut with hI | ⟨z,hz,hzy⟩
        · exact (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp hI)
        · have hz' : z = v := Finset.mem_singleton.mp hz
          subst z
          have hy' := (Finset.mem_erase.mp hy).2
          exact (not_lt_of_ge (hMax y hy')) (hRank hv hy' hzy)
      have hMap : rest.map emb = A.erase v := by
        ext y
        constructor
        · rintro hy
          obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
          exact (Finset.mem_filter.mp hz).2
        · intro hy
          exact Finset.mem_map.mpr ⟨⟨y,hRest y hy⟩,Finset.mem_filter.mpr ⟨by simp,hy⟩,rfl⟩
      have hsmaller : rest.card < n := by
        calc
          rest.card = (rest.map emb).card := (Finset.card_map _).symm
          _ = (A.erase v).card := congrArg Finset.card hMap
          _ < n := hCard ▸ Finset.card_erase_lt_of_mem hv
      have hrestAcyclic : InducedAcyclic (E.induce R) rest := by
        refine ⟨fun y => rank y.val, fun x y hx hy hxy => ?_⟩
        exact hRank (Finset.mem_of_mem_erase ((Finset.mem_filter.mp hx).2))
          (Finset.mem_of_mem_erase ((Finset.mem_filter.mp hy).2)) hxy
      obtain ⟨T,hT,hCovered⟩ := ih _ hsmaller R (E.induce R) rest rfl hrestAcyclic
      have hI : E.IsIndependent (I : Set W) := by
        intro x y hx hy
        have hxv : x = v := Finset.mem_singleton.mp hx
        have hyv : y = v := Finset.mem_singleton.mp hy
        rw [hxv,hyv]
        exact E.loopless v
      obtain ⟨Q,hQ,hTQ,hIQ⟩ := liftQuasiKernel E I hI T hT
      refine ⟨Q,hQ,fun y hy => ?_⟩
      by_cases he : y = v
      · exact hIQ (Finset.mem_singleton.mpr he)
      · have hmem : y ∈ rest.map emb := hMap.symm ▸ Finset.mem_erase.mpr ⟨he,hy⟩
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hmem
        have hzm : emb z ∈ (closedOut (E.induce R) T).map emb :=
          Finset.mem_map.mpr ⟨z,hCovered hz,rfl⟩
        exact closedOut_mono E hTQ (closedOut_induce_map E R T hzm)
    · obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel E
      exact ⟨Q,hQ,(Finset.not_nonempty_iff_eq_empty.mp hAne).symm ▸ Finset.empty_subset _⟩

end QuasiKernelBounds

open QuasiKernelBounds BorelGraphMission

theorem solution (n : ℕ) (D : Digraph (Fin n)) (I : Finset (Fin n))
    (hI : D.IsIndependent (I : Set (Fin n)))
    (T : Finset {x : Fin n // x ∉ closedOut D I})
    (hT : OutwardQuasiKernel (D.induce {x | x ∉ closedOut D I}) T) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Q ∧ I ⊆ closedOut D Q :=
  QuasiKernelBounds.liftAfterDeletion n D I hI T hT

#print axioms solution
