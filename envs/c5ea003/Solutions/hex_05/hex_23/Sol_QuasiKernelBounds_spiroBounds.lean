-- Prove2me | solution 1 for QuasiKernelBounds.spiroBounds
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-09T02:28:57.108812+00:00
-- url     : https://prove2.me/submissions/2eb8d6b2-65ab-440b-b87b-a27368a8180d

import Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import Definitions.hex_5b.hex_14.Def_QuasiKernelBoundsForward
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Tendsto

/- QuasiKernelBounds.KernelBasics -/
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

/- QuasiKernelBounds.Transport -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u v

variable {V : Type u} {W : Type v}

/-- Transport a digraph along a bijection of its vertices. -/
def relabel (e : W ≃ V) (D : Digraph V) : Digraph W where
  Arc x y := D.Arc (e x) (e y)
  loopless x := D.loopless (e x)

@[simp] theorem relabel_arc (e : W ≃ V) (D : Digraph V) (x y : W) :
    (relabel e D).Arc x y ↔ D.Arc (e x) (e y) := Iff.rfl

theorem relabel_oriented_iff (e : W ≃ V) (D : Digraph V) :
    IsOriented (relabel e D) ↔ IsOriented D := by
  constructor
  · intro h x y hxy hyx
    exact h (x := e.symm x) (y := e.symm y) (by simpa) (by simpa)
  · intro h x y hxy
    exact h hxy

theorem relabel_sourceFree_iff (e : W ≃ V) (D : Digraph V) :
    SourceFree (relabel e D) ↔ SourceFree D := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (e.symm y)
    exact ⟨e x,by simpa using hx⟩
  · intro h y
    obtain ⟨x,hx⟩ := h (e y)
    exact ⟨e.symm x,by simpa using hx⟩

@[simp] theorem mem_map_relabel (e : W ≃ V) (S : Finset W) (x : W) :
    e x ∈ S.map e.toEmbedding ↔ x ∈ S := by
  simp [Finset.mem_map_equiv]

variable [Fintype V] [Fintype W]

theorem closedOut_map_relabel (e : W ≃ V) (D : Digraph V) (S : Finset W) :
    (closedOut (relabel e D) S).map e.toEmbedding = closedOut D (S.map e.toEmbedding) := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  simp only [mem_map_relabel, mem_closedOut, relabel_arc]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨e x, (mem_map_relabel e _ _).mpr hx, hxy⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨e.symm x, (mem_map_relabel e _ _).mp (by simpa using hx), by simpa using hxy⟩

theorem quasiKernel_relabel_iff (e : W ≃ V) (D : Digraph V) (Q : Finset W) :
    OutwardQuasiKernel (relabel e D) Q ↔ OutwardQuasiKernel D (Q.map e.toEmbedding) := by
  have hmem (y : W) :
      e y ∈ closedOut D (closedOut D (Q.map e.toEmbedding)) ↔
        y ∈ closedOut (relabel e D) (closedOut (relabel e D) Q) := by
    rw [← closedOut_map_relabel, ← closedOut_map_relabel, mem_map_relabel]
  constructor
  · intro h
    refine ⟨?_,fun y => ?_⟩
    · intro x y hx hy hxy
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      exact h.1 ((mem_map_relabel e Q x).mp hx) ((mem_map_relabel e Q y).mp hy) hxy
    · obtain ⟨y,rfl⟩ := e.surjective y
      exact (hmem y).mpr (h.2 y)
  · intro h
    refine ⟨?_,fun y => (hmem y).mp (h.2 (e y))⟩
    intro x y hx hy hxy
    exact h.1 ((mem_map_relabel e Q x).mpr hx) ((mem_map_relabel e Q y).mpr hy) hxy

theorem eligible_relabel_iff (e : W ≃ V) (D : Digraph V) (x : W) :
    Eligible (relabel e D) x ↔ Eligible D (e x) := by
  constructor
  · rintro ⟨Q,hQ,hx⟩
    exact ⟨Q.map e.toEmbedding, (quasiKernel_relabel_iff e D Q).mp hQ,
      (mem_map_relabel _ _ _).mpr hx⟩
  · rintro ⟨Q,hQ,hx⟩
    let R := Q.map e.symm.toEmbedding
    have hmap : R.map e.toEmbedding = Q := by
      ext y
      obtain ⟨y,rfl⟩ := e.surjective y
      simp [R, Finset.mem_map_equiv]
    refine ⟨R,(quasiKernel_relabel_iff e D R).mpr (hmap.symm ▸ hQ),?_⟩
    exact (mem_map_relabel e R x).mp (hmap.symm ▸ hx)

theorem outNeighborsWithin_map_relabel (e : W ≃ V) (D : Digraph V) (S : Finset W) (x : W) :
    (outNeighborsWithin (relabel e D) S x).map e.toEmbedding =
      outNeighborsWithin D (S.map e.toEmbedding) (e x) := by
  classical
  ext y
  obtain ⟨y,rfl⟩ := e.surjective y
  simp [outNeighborsWithin]

/-- Keep one direction of each opposite pair, preserving undirected adjacency. -/
noncomputable def orient (D : Digraph V) : Digraph V where
  Arc x y := D.Arc x y ∧ (¬ D.Arc y x ∨ Fintype.equivFin V x < Fintype.equivFin V y)
  loopless x h := D.loopless x h.1

theorem orient_oriented (D : Digraph V) : IsOriented (orient D) := by
  intro x y hx hy
  exact (hx.2.resolve_left (fun hn => hn hy.1)).not_gt (hy.2.resolve_left (fun hn => hn hx.1))

theorem orient_adj (D : Digraph V) (x y : V) : (orient D).Adj x y ↔ D.Adj x y := by
  constructor
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h.1
  · intro h
    by_cases hx : D.Arc x y
    · by_cases hy : D.Arc y x
      · have hne : Fintype.equivFin V x ≠ Fintype.equivFin V y :=
          fun he => D.loopless x ((Fintype.equivFin V).injective he ▸ hx)
        exact (lt_or_gt_of_ne hne).imp (fun h => ⟨hx,Or.inr h⟩) (fun h => ⟨hy,Or.inr h⟩)
      · exact Or.inl ⟨hx,Or.inl hy⟩
    · exact Or.inr ⟨h.resolve_left hx,Or.inl hx⟩

theorem closeOut_orient_subset (D : Digraph V) (S : Finset V) :
    closedOut (orient D) S ⊆ closedOut D S := by
  intro y hy
  rw [mem_closedOut] at hy ⊢
  exact hy.imp id (fun ⟨x,hx,hxy⟩ => ⟨x,hx,hxy.1⟩)

theorem quasiKernel_of_orient (D : Digraph V) (Q : Finset V)
    (hQ : OutwardQuasiKernel (orient D) Q) : OutwardQuasiKernel D Q := by
  refine ⟨?_,fun y => closedOut_mono D (closeOut_orient_subset D Q)
    (closeOut_orient_subset D _ (hQ.2 y))⟩
  intro x y hx hy hxy
  rcases (orient_adj D x y).mpr (Or.inl hxy) with h | h
  · exact hQ.1 hx hy h
  · exact hQ.1 hy hx h

end QuasiKernelBounds

/- QuasiKernelBounds.CoveringStructure -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- All vertices that occur in at least one quasi-kernel. -/
noncomputable def eligibleVertices (D : Digraph V) : Finset V := by
  classical
  exact Finset.univ.filter (Eligible D)

@[simp] theorem mem_eligibleVertices (D : Digraph V) (x : V) :
    x ∈ eligibleVertices D ↔ Eligible D x := by
  classical
  simp [eligibleVertices]

theorem subset_eligibleVertices (D : Digraph V) (Q : Finset V) (hQ : OutwardQuasiKernel D Q) :
    Q ⊆ eligibleVertices D :=
  fun x hx => (mem_eligibleVertices _ _).2 ⟨Q,hQ,hx⟩

theorem quasiKernel_nonempty [Nonempty V] (D : Digraph V) (Q : Finset V)
    (hQ : OutwardQuasiKernel D Q) : Q.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty V›
  by_contra h
  have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have he' : closedOut D (∅ : Finset V) = ∅ := by
    ext y
    simp [mem_closedOut]
  have hx := hQ.2 x
  rw [he,he',he'] at hx
  exact Finset.notMem_empty x hx

theorem exists_max_eligible_coverage (D : Digraph V) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      ∀ T : Finset V, OutwardQuasiKernel D T →
        ((closedOut D T) ∩ eligibleVertices D).card ≤ ((closedOut D Q) ∩ eligibleVertices D).card := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter (OutwardQuasiKernel D)
  obtain ⟨T,hT⟩ := existsOutwardQuasiKernel D
  have hne : candidates.Nonempty := ⟨T, by simp [candidates,hT]⟩
  obtain ⟨Q,hQ,hMax⟩ := candidates.exists_max_image
    (fun Q => ((closedOut D Q) ∩ eligibleVertices D).card) hne
  exact ⟨Q,(Finset.mem_filter.mp hQ).2,fun R hR => hMax R (by simp [candidates,hR])⟩

theorem eligible_residual_subset (D : Digraph V) (I : Finset V) (hI : D.IsIndependent (I : Set V)) :
    (eligibleVertices (D.induce {x | x ∉ closedOut D I})).map
        (subtypeEmbedding (fun x => x ∉ closedOut D I)) ⊆
      eligibleVertices D \ closedOut D I := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨T,hT,hyT⟩ := (mem_eligibleVertices _ _).mp hy
  obtain ⟨Q,hQ,hTQ,_⟩ := liftQuasiKernel D I hI T hT
  exact Finset.mem_sdiff.mpr
    ⟨subset_eligibleVertices D Q hQ (hTQ (Finset.mem_map.mpr ⟨y,hyT,rfl⟩)), y.property⟩

theorem eligible_residual_card_le (D : Digraph V) (I : Finset V)
    (hI : D.IsIndependent (I : Set V)) :
    (eligibleVertices (D.induce {x | x ∉ closedOut D I})).card ≤
      (eligibleVertices D).card - ((closedOut D I) ∩ eligibleVertices D).card := by
  have h := Finset.card_le_card (eligible_residual_subset D I hI)
  rw [Finset.card_map] at h
  have hDiff : eligibleVertices D \ closedOut D I =
      eligibleVertices D \ (closedOut D I ∩ eligibleVertices D) := by
    ext x
    simp [Finset.mem_sdiff]
  rw [hDiff,Finset.card_sdiff_of_subset Finset.inter_subset_right] at h
  exact h

/-- Every member is a quasi-kernel, and their closed out-neighborhoods cover the graph. -/
def IsCoveringFamily (D : Digraph V) {k : ℕ} (Q : Fin k → Finset V) : Prop :=
  (∀ i, OutwardQuasiKernel D (Q i)) ∧ ∀ x : V, ∃ i, x ∈ closedOut D (Q i)

/-- Use a nonnegative monotone potential on eligible counts to bound the number of deletions. -/
theorem coveringFamily_of_potential_of_property (N : ℕ) (score : ℕ → ℝ)
    (hNonneg : ∀ m, 0 ≤ score m) (hMono : Monotone score)
    (P : ∀ {W : Type u}, Digraph W → Prop)
    (hInduce : ∀ (W : Type u) (E : Digraph W) (S : Set W), P E → P (E.induce S))
    (hChoose : ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W ≤ N →
      Nonempty W → ∀ E : Digraph W, P E →
        ∃ Q : Finset W, OutwardQuasiKernel E Q ∧
          score ((eligibleVertices E).card - ((closedOut E Q) ∩ eligibleVertices E).card) + 1 ≤
            score (eligibleVertices E).card)
    (D : Digraph V) (hD : P D) (hV : Fintype.card V ≤ N) :
    ∃ (k : ℕ) (Q : Fin k → Finset V), (k : ℝ) ≤ score (eligibleVertices D).card ∧
      IsCoveringFamily D Q := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W],
      Fintype.card W = n → n ≤ N → ∀ E : Digraph W, P E →
        ∃ (k : ℕ) (Q : Fin k → Finset W), (k : ℝ) ≤ score (eligibleVertices E).card ∧
          IsCoveringFamily E Q from h _ V rfl hV D hD
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hW hn E hE
    by_cases hNe : Nonempty W
    · letI : Nonempty W := hNe
      obtain ⟨Q,hQ,hDrop⟩ := hChoose W (hW ▸ hn) hNe E hE
      let R : Set W := {x | x ∉ closedOut E Q}
      have hR : Fintype.card R < n := by
        change Fintype.card {x : W // x ∉ closedOut E Q} < n
        rw [complement_closedOut_card, ← hW]
        apply (Finset.card_compl_lt_iff_nonempty _).mpr
        exact (quasiKernel_nonempty E Q hQ).mono (subset_closedOut E Q)
      have hProp : P (E.induce R) := hInduce W E R hE
      obtain ⟨k,T,hk,hT,hCover⟩ := ih _ hR R rfl (hR.le.trans hn) (E.induce R) hProp
      have hLift (i : Fin k) : ∃ P : Finset W, OutwardQuasiKernel E P ∧
          (closedOut (E.induce R) (T i)).map (subtypeEmbedding (· ∈ R)) ⊆ closedOut E P := by
        obtain ⟨P,hP,hTP,_⟩ := liftQuasiKernel E Q hQ.1 (T i) (hT i)
        exact ⟨P,hP,(closedOut_induce_map E R (T i)).trans (closedOut_mono E hTP)⟩
      choose P hP hCP using hLift
      refine ⟨k+1,Fin.cases Q P,?_ ,?_ ,?_⟩
      · have hle := hMono (eligible_residual_card_le E Q hQ.1)
        push_cast
        linarith only [hk,hDrop,hle]
      · intro i
        exact Fin.cases hQ hP i
      · intro x
        by_cases hx : x ∈ closedOut E Q
        · exact ⟨0,hx⟩
        · let y : R := ⟨x,hx⟩
          obtain ⟨i,hi⟩ := hCover y
          exact ⟨i.succ,hCP i (Finset.mem_map.mpr ⟨y,hi,rfl⟩)⟩
    · letI : IsEmpty W := not_nonempty_iff.mp hNe
      exact ⟨0,Fin.elim0,by simpa using hNonneg (eligibleVertices E).card,
        fun i => i.elim0, isEmptyElim⟩

/-- Use an eligible-coverage potential on oriented graphs. -/
theorem coveringFamily_of_potential (N : ℕ) (score : ℕ → ℝ)
    (hNonneg : ∀ m, 0 ≤ score m) (hMono : Monotone score)
    (hChoose : ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W ≤ N →
      Nonempty W → ∀ E : Digraph W, IsOriented E →
        ∃ Q : Finset W, OutwardQuasiKernel E Q ∧
          score ((eligibleVertices E).card - ((closedOut E Q) ∩ eligibleVertices E).card) + 1 ≤
            score (eligibleVertices E).card)
    (D : Digraph V) (hD : IsOriented D) (hV : Fintype.card V ≤ N) :
    ∃ (k : ℕ) (Q : Fin k → Finset V), (k : ℝ) ≤ score (eligibleVertices D).card ∧
      IsCoveringFamily D Q :=
  coveringFamily_of_potential_of_property N score hNonneg hMono (fun E => IsOriented E)
    (fun _ _ _ hE {x y} => hE (x := x.val) (y := y.val)) hChoose D hD hV

end QuasiKernelBounds

/- QuasiKernelBounds.PoolSampling -/
set_option autoImplicit false

namespace QuasiKernelBounds.BernoulliSample

open scoped BigOperators

variable {V : Type*}

/-- A seed retains each vertex whose bit is set. -/
def sample (X : Finset V) (seed : V → Bool) : Finset V :=
  X.filter (fun x => seed x = true)

@[simp] theorem mem_sample (X : Finset V) (seed : V → Bool) (x : V) :
    x ∈ sample X seed ↔ x ∈ X ∧ seed x = true :=
  Finset.mem_filter

theorem sample_subset (X : Finset V) (seed : V → Bool) : sample X seed ⊆ X :=
  Finset.filter_subset _ _

variable [Fintype V]

/-- The mass of one bit in the Bernoulli law. -/
def bitMass (p : ℝ) (a : Bool) : ℝ :=
  if a then p else 1 - p

/-- Product probability of a particular seed. -/
def mass (p : ℝ) (seed : V → Bool) : ℝ :=
  ∏ x : V, bitMass p (seed x)

/-- Expectation under the independent Bernoulli law on the vertices. -/
noncomputable def expect (p : ℝ) (f : (V → Bool) → ℝ) : ℝ := by
  classical
  exact ∑ seed, mass p seed * f seed

/-- Probability of an event under the independent Bernoulli law. -/
noncomputable def prob (p : ℝ) (A : (V → Bool) → Prop) : ℝ := by
  classical
  exact expect p (fun seed => if A seed then 1 else 0)

theorem mass_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (seed : V → Bool) :
    0 ≤ mass p seed := by
  unfold mass
  apply Finset.prod_nonneg
  intro x _
  unfold bitMass
  split_ifs
  · exact hp₀
  · linarith

theorem expect_mono {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {f g : (V → Bool) → ℝ} (h : ∀ seed, f seed ≤ g seed) :
    expect p f ≤ expect p g := by
  classical
  unfold expect
  exact Finset.sum_le_sum (fun seed _ => mul_le_mul_of_nonneg_left
    (h seed) (mass_nonneg hp₀ hp₁ seed))

theorem expect_product (p : ℝ) (f : V → Bool → ℝ) :
    expect p (fun seed => ∏ x : V, f x (seed x)) =
      ∏ x : V, ((1 - p) * f x false + p * f x true) := by
  classical
  unfold expect mass
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x b => bitMass p b * f x b)]
  simp [bitMass, add_comm]

theorem expect_const (p c : ℝ) : expect (V := V) p (fun _ => c) = c := by
  classical
  have h₁ : expect (V := V) p (fun _ => 1) = 1 := by
    simpa using expect_product (V := V) p (fun _ _ => 1)
  have hMass : ∑ seed : V → Bool, mass p seed = 1 := by simpa [expect] using h₁
  simp [expect, ← Finset.sum_mul, hMass]

theorem expect_add (p : ℝ) (f g : (V → Bool) → ℝ) :
    expect p (fun s => f s + g s) = expect p f + expect p g := by
  classical
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (p : ℝ) (f g : (V → Bool) → ℝ) :
    expect p (fun s => f s - g s) = expect p f - expect p g := by
  classical
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_scale (p c : ℝ) (f : (V → Bool) → ℝ) :
    expect p (fun s => c * f s) = c * expect p f := by
  classical
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem expect_div (p c : ℝ) (f : (V → Bool) → ℝ) :
    expect p (fun s => f s / c) = expect p f / c := by
  simpa only [div_eq_mul_inv, mul_comm] using expect_scale p c⁻¹ f

theorem expect_sum {ι : Type*} (p : ℝ) (A : Finset ι) (f : ι → (V → Bool) → ℝ) :
    expect p (fun seed => ∑ x ∈ A, f x seed) = ∑ x ∈ A, expect p (f x) := by
  classical
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem exists_ge_expect {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (f : (V → Bool) → ℝ) :
    ∃ seed, expect p f ≤ f seed := by
  classical
  obtain ⟨seed, _, hseed⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨seed, (expect_mono hp₀ hp₁ (fun r => hseed r (Finset.mem_univ r))).trans ?_⟩
  simp [expect_const]

theorem prob_mono {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {A B : (V → Bool) → Prop}
    (hAB : ∀ seed, A seed → B seed) : prob p A ≤ prob p B := by
  classical
  apply expect_mono hp₀ hp₁
  intro seed
  by_cases hA : A seed
  · simp [hA, hAB seed hA]
  · by_cases hB : B seed <;> simp [hA, hB]

theorem prob_exists_mem_le {ι : Type*} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset ι) (A : ι → (V → Bool) → Prop) :
    prob p (fun seed => ∃ i ∈ S, A i seed) ≤ ∑ i ∈ S, prob p (A i) := by
  classical
  unfold prob
  rw [← expect_sum]
  apply expect_mono hp₀ hp₁
  intro seed
  split_ifs with h
  · obtain ⟨i, hi, hA⟩ := h
    exact (by simp [hA] : (1 : ℝ) ≤ (if A i seed then 1 else 0)).trans
      (Finset.single_le_sum (f := fun j => if A j seed then (1 : ℝ) else 0) (fun j _ => by positivity) hi)
  · exact Finset.sum_nonneg (fun j _ => by positivity)

theorem prob_contains (p : ℝ) (A : Finset V) :
    prob p (fun seed => ∀ x ∈ A, seed x = true) = p ^ A.card := by
  classical
  unfold prob
  have hproduct (seed : V → Bool) :
      (if ∀ x ∈ A, seed x = true then (1 : ℝ) else 0) =
        ∏ x : V, if x ∈ A then (if seed x = true then 1 else 0) else 1 := by
    rw [Finset.prod_ite_mem_eq]
    rw [Finset.prod_ite_zero]
    simp
  let f (x : V) (b : Bool) : ℝ := if x ∈ A then (if b = true then 1 else 0) else 1
  calc
    _ = expect p (fun seed => ∏ x, f x (seed x)) := by
      congr 1
      funext seed
      by_cases h : ∀ x ∈ A, seed x = true
      · have h' := hproduct seed
        simp only [if_pos h] at h' ⊢
        exact h'
      · have h' := hproduct seed
        simp only [if_neg h] at h' ⊢
        exact h'
    _ = ∏ x, ((1 - p) * f x false + p * f x true) := expect_product p f
    _ = ∏ x : V, if x ∈ A then p else 1 := by
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x ∈ A <;> simp [f, hx]
    _ = p ^ A.card := by rw [Finset.prod_ite_mem_eq, Finset.prod_const]

theorem expect_card_sample (p : ℝ) (X : Finset V) :
    expect p (fun seed => ((sample X seed).card : ℝ)) = p * X.card := by
  classical
  have hcard (seed : V → Bool) : ((sample X seed).card : ℝ) =
      ∑ x ∈ X, if seed x = true then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [hcard, expect_sum]
  calc
    ∑ x ∈ X, expect p (fun seed => if seed x = true then 1 else 0) =
        ∑ _x ∈ X, p := by
      apply Finset.sum_congr rfl
      intro x _
      simpa [prob] using prob_contains p ({x} : Finset V)
    _ = p * X.card := by simp [mul_comm]

theorem expect_sample_power (p t : ℝ) (A : Finset V) :
    expect p (fun seed => t ^ (sample A seed).card) = (1 - p + p * t) ^ A.card := by
  classical
  have hpow (seed : V → Bool) : t ^ (sample A seed).card =
      ∏ x : V, if x ∈ A then (if seed x = true then t else 1) else 1 := by
    rw [Finset.prod_ite_mem_eq, ← Finset.prod_filter, Finset.prod_const]
    rfl
  let f (x : V) (b : Bool) : ℝ := if x ∈ A then (if b = true then t else 1) else 1
  calc
    _ = expect p (fun seed => ∏ x, f x (seed x)) := congrArg (expect p) (funext hpow)
    _ = ∏ x, ((1 - p) * f x false + p * f x true) := expect_product p f
    _ = ∏ x : V, if x ∈ A then (1 - p + p * t) else 1 := by
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x ∈ A <;> simp [f, hx]
    _ = (1 - p + p * t) ^ A.card := by rw [Finset.prod_ite_mem_eq, Finset.prod_const]

theorem prob_large_intersection_le {p t r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (ht : 1 ≤ t) (A : Finset V) :
    prob p (fun seed => r ≤ (sample A seed).card) ≤
      (1 - p + p * t) ^ A.card / Real.rpow t r := by
  classical
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  unfold prob
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht₀ _)).2
  rw [mul_comm, ← expect_scale, ← expect_sample_power]
  apply expect_mono hp₀ hp₁
  intro seed
  split_ifs with h
  · rw [mul_one, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht h
  · simp [pow_nonneg ht₀.le]

end QuasiKernelBounds.BernoulliSample

/- QuasiKernelBounds.PoolGraph -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators
open BernoulliSample

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The directed arcs with both endpoints in the pool. -/
noncomputable def poolArcs (D : Digraph V) (X : Finset V) : Finset (V × V) := by
  classical
  exact (X ×ˢ X).filter fun xy => D.Arc xy.1 xy.2

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_poolArcs (D : Digraph V) (X : Finset V) (xy : V × V) :
    xy ∈ poolArcs D X ↔ (xy.1 ∈ X ∧ xy.2 ∈ X) ∧ D.Arc xy.1 xy.2 := by
  classical
  simp [poolArcs]

omit [Fintype V] in
theorem poolArcs_card_le (D : Digraph V) (X : Finset V) (b : ℕ)
    (hD : ∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) :
    (poolArcs D X).card ≤ b * X.card := by
  classical
  let fiber (x : V) := (outNeighborsWithin D X x).map
    { toFun := fun y => (x, y), inj' := fun _ _ h => congrArg Prod.snd h }
  have hFib : poolArcs D X = X.biUnion fiber := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨hx, hy⟩, hxy⟩ := (mem_poolArcs D X (x,y)).mp h
      apply Finset.mem_biUnion.mpr
      refine ⟨x, hx, Finset.mem_map.mpr ⟨y, ?_, rfl⟩⟩
      simp [outNeighborsWithin, hy, hxy]
    · intro h
      obtain ⟨v,hv,hmem⟩ := Finset.mem_biUnion.mp h
      obtain ⟨u,hu,hvu⟩ := Finset.mem_map.mp hmem
      have hx : v = x := congrArg Prod.fst hvu
      have hy : u = y := congrArg Prod.snd hvu
      subst v
      subst u
      have h' : y ∈ X ∧ D.Arc x y := by simpa [outNeighborsWithin] using hu
      exact (mem_poolArcs D X (x,y)).mpr ⟨⟨hv,h'.1⟩,h'.2⟩
  rw [hFib]
  calc
    _ ≤ ∑ x ∈ X, (fiber x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ X, b := Finset.sum_le_sum (fun x hx => by simpa [fiber] using hD x hx)
    _ = b * X.card := by simp [mul_comm]

theorem expect_poolArcs_sample (p : ℝ) (D : Digraph V) (X : Finset V) :
    expect p (fun seed => ((poolArcs D (sample X seed)).card : ℝ)) =
      p ^ 2 * (poolArcs D X).card := by
  classical
  have hCard (seed : V → Bool) :
      ((poolArcs D (sample X seed)).card : ℝ) =
        ∑ xy ∈ poolArcs D X,
          if seed xy.1 = true ∧ seed xy.2 = true then 1 else 0 := by
    rw [Finset.sum_boole]
    have hFilter : poolArcs D (sample X seed) = (poolArcs D X).filter
        (fun xy => seed xy.1 = true ∧ seed xy.2 = true) := by
      ext ⟨x,y⟩
      simp only [mem_poolArcs, mem_sample, Finset.mem_filter]
      tauto
    rw [hFilter]
  simp_rw [hCard, expect_sum]
  calc
    _ = ∑ _xy ∈ poolArcs D X, p ^ 2 := by
      apply Finset.sum_congr rfl
      intro xy hxy
      have hne : xy.1 ≠ xy.2 := by
        intro he
        have hArc := ((mem_poolArcs D X xy).mp hxy).2
        rw [← he] at hArc
        exact D.loopless xy.1 hArc
      have h2 : ({xy.1,xy.2} : Finset V).card = 2 := by
        simp [hne]
      have hEvent :
          (fun seed : V → Bool => (seed xy.1 = true ∧ seed xy.2 = true)) =
            (fun seed => ∀ x ∈ ({xy.1,xy.2} : Finset V), seed x = true) := by
        funext seed
        apply propext
        simp
      simpa [prob, h2, ← hEvent] using prob_contains p ({xy.1,xy.2} : Finset V)
    _ = p ^ 2 * (poolArcs D X).card := by simp [mul_comm]

/-- A linear payoff chooses one sample that is large, sparse, and outside the bad event. -/
theorem choose_sparse_sample {p b : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hb : 0 < b)
    (D : Digraph V) (X : Finset V) (hX : X.Nonempty)
    (hArcs : ((poolArcs D X).card : ℝ) ≤ b * X.card)
    (Bad : (V → Bool) → Prop) (hBad : prob p Bad ≤ p / 4) :
    ∃ seed, ¬ Bad seed ∧ p * X.card / 2 ≤ ((sample X seed).card : ℝ) ∧
      ((poolArcs D (sample X seed)).card : ℝ) ≤ 4 * p * b * (sample X seed).card := by
  classical
  let score (seed : V → Bool) : ℝ :=
    ((sample X seed).card : ℝ) - (poolArcs D (sample X seed)).card / (4 * p * b) -
      (X.card : ℝ) * (if Bad seed then 1 else 0)
  have hb' : 0 < 4 * p * b := by positivity
  have hX' : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hX
  have hBoundArcs :
      p ^ 2 * ((poolArcs D X).card : ℝ) / (4 * p * b) ≤ p * X.card / 4 := by
    apply (div_le_iff₀ hb').2
    calc
      _ ≤ p ^ 2 * (b * X.card) := by gcongr
      _ = _ := by ring
  have hScore : p * X.card / 2 ≤ expect p score := by
    unfold score
    rw [expect_sub, expect_sub, expect_div, expect_card_sample, expect_poolArcs_sample, expect_scale]
    change p * X.card / 2 ≤
      p * X.card - p^2 * (poolArcs D X).card / (4*p*b) - (X.card : ℝ) * prob p Bad
    have h := mul_le_mul_of_nonneg_left hBad hX'.le
    linarith
  obtain ⟨seed, hs⟩ := exists_ge_expect hp.le hp₁ score
  have hs' := hScore.trans hs
  have hNonneg : 0 ≤ ((poolArcs D (sample X seed)).card : ℝ) / (4*p*b) := by positivity
  have hLe : ((sample X seed).card : ℝ) ≤ X.card := by
    exact_mod_cast Finset.card_le_card (sample_subset X seed)
  have hClear : ¬ Bad seed := by
    intro h
    simp [score, h] at hs'
    nlinarith [mul_pos hp hX']
  refine ⟨seed,hClear,?_ ,?_⟩
  · simp [score, hClear] at hs'
    linarith
  · simp [score, hClear] at hs'
    rw [mul_comm (4 * p * b)]
    apply (div_le_iff₀ hb').mp
    nlinarith [mul_pos hp hX']

end QuasiKernelBounds

/- QuasiKernelBounds.SpiroRegions -/
set_option autoImplicit false

namespace QuasiKernelBounds
namespace SpiroCounting

open BorelGraphMission

universe u v

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V]

/-- Pull back arcs along a vertex embedding. -/
def embedded (D : Digraph V) (e : W ↪ V) : Digraph W where
  Arc x y := D.Arc (e x) (e y)
  loopless x := D.loopless (e x)

/-- Subgraph from which every quasi-kernel extends back to the original graph. -/
def Liftable (D : Digraph V) (e : W ↪ V) : Prop :=
  ∀ T : Finset W, OutwardQuasiKernel (embedded D e) T →
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧ T.map e ⊆ Q

/-- Original eligible vertices that remain in the subgraph. -/
noncomputable def remaining (D : Digraph V) (e : W ↪ V) : Finset V :=
  (Finset.univ.map e) ∩ eligibleVertices D

/-- Number of arcs from an original eligible vertex into the chosen set of eligible heads. -/
noncomputable def load (D : Digraph V) (P : Finset V) : ℕ :=
  ((poolArcs D (eligibleVertices D)).filter fun a => a.2 ∈ P).card

theorem load_le_total (D : Digraph V) (P : Finset V) :
    load D P ≤ (poolArcs D (eligibleVertices D)).card :=
  Finset.card_filter_le _ _

theorem load_union (D : Digraph V) {P Q : Finset V} (h : Disjoint P Q) :
    load D (P ∪ Q) = load D P + load D Q := by
  unfold load
  have hfilter : (poolArcs D (eligibleVertices D)).filter (fun a => a.2 ∈ P ∪ Q) =
      (poolArcs D (eligibleVertices D)).filter (fun a => a.2 ∈ P ∨ a.2 ∈ Q) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_union]
  rw [hfilter, Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun a ha hb =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem closedOut_map_embedded (D : Digraph V) (e : W ↪ V) (T : Finset W) :
    (closedOut (embedded D e) T).map e ⊆ closedOut D (T.map e) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  rcases (mem_closedOut _ _ _).mp hx with h | ⟨v,hv,hvx⟩
  · exact subset_closedOut _ _ (Finset.mem_map.mpr ⟨x,h,rfl⟩)
  · exact (mem_closedOut _ _ _).mpr (Or.inr ⟨e v,Finset.mem_map.mpr ⟨v,hv,rfl⟩,hvx⟩)

section Deletion

variable [DecidableEq W]

abbrev Residual (D : Digraph V) (e : W ↪ V) (I : Finset W) :=
  {x : W // x ∉ closedOut (embedded D e) I}

abbrev residualEmbedding (D : Digraph V) (e : W ↪ V) (I : Finset W) : Residual D e I ↪ V :=
  (subtypeEmbedding _).trans e

theorem liftable_residual (D : Digraph V) (e : W ↪ V) (hLift : Liftable D e)
    (I : Finset W) (hI : (embedded D e).IsIndependent (I : Set W)) :
    Liftable D (residualEmbedding D e I) := by
  intro T hT
  obtain ⟨Q,hQ,hTQ,_⟩ := liftQuasiKernel (embedded D e) I hI T hT
  obtain ⟨P,hP,hQP⟩ := hLift Q hQ
  refine ⟨P,hP,?_⟩
  rw [← Finset.map_map]
  exact (Finset.map_subset_map.mpr hTQ).trans hQP

theorem remaining_residual (D : Digraph V) (e : W ↪ V) (I : Finset W) :
    remaining D (residualEmbedding D e I) =
      remaining D e \ (closedOut (embedded D e) I).map e := by
  ext y
  constructor
  · intro hy
    obtain ⟨hImage,hEligible⟩ := Finset.mem_inter.mp hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hImage
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
      ⟨Finset.mem_map.mpr ⟨(z.val : W), Finset.mem_univ _, rfl⟩,hEligible⟩,?_⟩
    rintro h
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp h
    have he' : x = z.val := e.injective he
    exact z.property (by rwa [← he'])
  · intro hy
    obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hImage,hEligible⟩ := Finset.mem_inter.mp hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hImage
    have hx : x ∉ closedOut (embedded D e) I := fun h =>
      hy' (Finset.mem_map.mpr ⟨x,h,rfl⟩)
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩,hEligible⟩

theorem remaining_residual_le_loss (D : Digraph V) (e : W ↪ V) (hLift : Liftable D e)
    {r : ℕ} (hr : ∀ Q : Finset V, OutwardQuasiKernel D Q →
      ((closedOut D Q) ∩ eligibleVertices D).card ≤ r)
    (I : Finset W) (hI : OutwardQuasiKernel (embedded D e) I) :
    (remaining D e).card ≤ (remaining D (residualEmbedding D e I)).card + r := by
  obtain ⟨Q,hQ,hIQ⟩ := hLift I hI
  let lost := (closedOut (embedded D e) I).map e ∩ remaining D e
  have hSub : lost ⊆ closedOut D Q ∩ eligibleVertices D := by
    intro x hx
    obtain ⟨hx,hR⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr
      ⟨closedOut_mono D hIQ (closedOut_map_embedded D e I hx), (Finset.mem_inter.mp hR).2⟩
  have hD : remaining D e \ lost = remaining D (residualEmbedding D e I) := by
    rw [remaining_residual]
    ext x
    simp [lost,Finset.mem_sdiff]
  have hCard := Finset.card_sdiff_add_card_eq_card
    (show lost ⊆ remaining D e from Finset.inter_subset_right)
  rw [hD] at hCard
  exact hCard ▸ Nat.add_le_add_left ((Finset.card_le_card hSub).trans (hr Q hQ)) _

theorem exists_maximal_kernel (E : Digraph W) :
    ∃ I : Finset W, OutwardQuasiKernel E I ∧
      ∀ x ∉ closedOut E I, ∃ y ∈ I, E.Arc x y := by
  let candidates := (Finset.univ : Finset W).powerset.filter (fun T =>
    @decide (OutwardQuasiKernel E T) (Classical.propDecidable _) = true)
  obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel E
  have hne : candidates.Nonempty := ⟨Q, by simp [candidates,hQ]⟩
  obtain ⟨I,hI,hMax⟩ := candidates.exists_max_image Finset.card hne
  have hI' : OutwardQuasiKernel E I := by simpa [candidates] using hI
  refine ⟨I,hI',?_⟩
  intro x hx
  by_contra! h
  have hxI : x ∉ I := fun hx' => hx (subset_closedOut _ _ hx')
  have hNew : OutwardQuasiKernel E (insert x I) := by
    refine ⟨?_, fun y => closedOut_mono E (closedOut_mono E (Finset.subset_insert _ _)) (hI'.2 y)⟩
    intro y z hy hz hArc
    have hy' : y ∈ insert x I := hy
    have hz' : z ∈ insert x I := hz
    rcases Finset.mem_insert.mp hy' with ey | hyI
    · rcases Finset.mem_insert.mp hz' with ez | hzI
      · rw [ey,ez] at hArc
        exact E.loopless x hArc
      · exact h z hzI (by rwa [← ey])
    · rcases Finset.mem_insert.mp hz' with ez | hzI
      · exact hx ((mem_closedOut _ _ _).mpr (Or.inr ⟨y,hyI,by rwa [← ez]⟩))
      · exact hI'.1 hyI hzI hArc
  have hContr := hMax (insert x I) (by simp [candidates,hNew])
  rw [Finset.card_insert_of_notMem hxI] at hContr
  omega

/-- A maximal quasi-kernel receives an arc from each surviving eligible vertex. -/
theorem load_pivot_ge_remaining (D : Digraph V) (e : W ↪ V) (I : Finset W)
    (hI : ∀ x ∉ closedOut (embedded D e) I, ∃ y ∈ I, (embedded D e).Arc x y)
    (hEligible : I.map e ⊆ eligibleVertices D) :
    (remaining D (residualEmbedding D e I)).card ≤ load D (I.map e) := by
  classical
  let S := remaining D (residualEmbedding D e I)
  have hall (x : S) : ∃ y ∈ I.map e, D.Arc x.val y := by
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp (Finset.mem_inter.mp x.property).1
    obtain ⟨y,hy,hzy⟩ := hI z.val z.property
    exact ⟨e y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,hz ▸ hzy⟩
  choose f hf ha using hall
  let arcs := (poolArcs D (eligibleVertices D)).filter fun a => a.2 ∈ I.map e
  have hi : Function.Injective (fun x : S => (x.val,f x)) := fun x y h =>
    Subtype.ext (congrArg Prod.fst h)
  have hmem (x : S) : (x.val,f x) ∈ arcs := Finset.mem_filter.mpr
    ⟨(mem_poolArcs _ _ _).2 ⟨⟨(Finset.mem_inter.mp x.property).2,hEligible (hf x)⟩,ha x⟩,hf x⟩
  have hCard := Fintype.card_le_of_injective (fun x : S => (⟨(x.val,f x),hmem x⟩ : arcs))
    (fun _ _ h => hi (congrArg Subtype.val h))
  simpa only [Fintype.card_coe] using hCard

end Deletion
end SpiroCounting
end QuasiKernelBounds

/- QuasiKernelBounds.IterLog -/
set_option autoImplicit false

namespace QuasiKernelBounds

open Filter

theorem powTower_pos (k : ℕ) : 0 < powTower k := by
  cases k with
  | zero => decide
  | succ k => exact pow_pos (by decide : 0 < (2 : ℕ)) _

theorem powTower_strictMono : StrictMono powTower := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact Nat.lt_two_pow_self

theorem powTower_ge_index (k : ℕ) : k + 1 ≤ powTower k := by
  induction k with
  | zero => decide
  | succ k ih =>
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt (powTower_strictMono (Nat.lt_succ_self k)))

/-- The tower thresholds are exact, including at their endpoints. -/
theorem iterLogFactor_threshold (x : ℝ) (k : ℕ) :
    iterLogFactor x ≤ k + 1 ↔ x ≤ (powTower k : ℝ) := by
  unfold iterLogFactor
  rw [Nat.add_comm 1, Nat.add_le_add_iff_right, Nat.find_le_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    have he : max 1 x ≤ (powTower j : ℝ) := Nat.ceil_le.mp h
    exact (le_max_right (1 : ℝ) x).trans (he.trans (by
      exact_mod_cast powTower_strictMono.monotone hj))
  · intro hx
    refine ⟨k,le_rfl,Nat.ceil_le.mpr (max_le ?_ hx)⟩
    exact_mod_cast powTower_pos k

theorem iterLogFactor_pos (x : ℝ) : 0 < iterLogFactor x := by
  unfold iterLogFactor
  omega

theorem iterLogFactor_le_of_le_tower {x : ℝ} {k : ℕ} (h : x ≤ (powTower k : ℝ)) :
    iterLogFactor x ≤ k + 1 := (iterLogFactor_threshold _ _).mpr h

theorem le_tower_of_iterLogFactor_le {x : ℝ} {k : ℕ} (h : iterLogFactor x ≤ k + 1) :
    x ≤ (powTower k : ℝ) := (iterLogFactor_threshold _ _).mp h

theorem iterLogFactor_mono : Monotone iterLogFactor := by
  intro x y hxy
  let k := iterLogFactor y - 1
  have hk : k + 1 = iterLogFactor y := by have hy := iterLogFactor_pos y; dsimp [k]; omega
  rw [← hk]
  exact iterLogFactor_le_of_le_tower (hxy.trans (le_tower_of_iterLogFactor_le (le_of_eq hk.symm)))

theorem iterLogFactor_le_ceil_succ (x : ℝ) : iterLogFactor x ≤ ⌈x⌉₊ + 1 :=
  iterLogFactor_le_of_le_tower ((Nat.le_ceil x).trans (by
    exact_mod_cast (Nat.le_succ ⌈x⌉₊).trans (powTower_ge_index _)))

theorem iterLogFactor_tendsto_atTop : Tendsto iterLogFactor atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop ((powTower n : ℝ) + 1)] with x hx
  by_contra! hn
  have ht := le_tower_of_iterLogFactor_le (k := n) (by omega : iterLogFactor x ≤ n + 1)
  linarith

private theorem sq_le_two_pow_of_four_le (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2 : ℕ) m]
    have hmInt : (4 : ℤ) ≤ m := by exact_mod_cast hm
    have hm' : ((m + 1)^2 : ℕ) ≤ 2 * m^2 := by
      exact_mod_cast (show ((m : ℤ) + 1)^2 ≤ 2*(m : ℤ)^2 by
        nlinarith [sq_nonneg ((m : ℤ)-4)])
    exact hm'.trans (by omega)

theorem powTower_sq_le_next (k : ℕ) : powTower k ^ 2 ≤ powTower (k + 1) := by
  rcases k with _ | (_ | k)
  · decide
  · decide
  · have h : 4 ≤ powTower (k + 2) := by
      change powTower 2 ≤ powTower (k+2)
      exact powTower_strictMono.monotone (by omega)
    exact sq_le_two_pow_of_four_le _ h

theorem iterLogFactor_le_succ_of_le_pow {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ x ^ 2) :
    iterLogFactor y ≤ iterLogFactor x + 1 := by
  let k := iterLogFactor x - 1
  have hpos := iterLogFactor_pos x
  have hk : k + 1 = iterLogFactor x := by dsimp [k]; omega
  have ht := le_tower_of_iterLogFactor_le (le_of_eq hk.symm)
  have hbound : y ≤ (powTower (k+1) : ℝ) :=
    hy.trans ((pow_le_pow_left₀ (zero_le_one.trans hx) ht 2).trans (by
      exact_mod_cast powTower_sq_le_next k))
  simpa only [hk] using iterLogFactor_le_of_le_tower hbound

/-- A fixed scale factor and a square cause at most a fixed number of extra iterations. -/
theorem iterLogFactor_le_add_of_le_smul_sq {a x y : ℝ} (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hy : y ≤ a * x ^ 2) :
    iterLogFactor y ≤ iterLogFactor x + iterLogFactor a + 2 := by
  let b := max a x
  have hb : 1 ≤ b := ha.trans (le_max_left _ _)
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hbound : y ≤ (b^2)^2 := by
    calc
      y ≤ a * x^2 := hy
      _ ≤ b * b^2 := mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hx' (le_max_right _ _) 2)
        (sq_nonneg x) hb'
      _ ≤ (b^2)^2 := by
        have h : b*b^2 ≤ b^2*b^2 := mul_le_mul_of_nonneg_right
          (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hb hb') (sq_nonneg b)
        simpa only [pow_two] using h
  have h1 := iterLogFactor_le_succ_of_le_pow (x := b^2) (show 1 ≤ b^2 by
    exact one_le_pow₀ hb) hbound
  have h2 := iterLogFactor_le_succ_of_le_pow hb (y := b^2) le_rfl
  have h3 : iterLogFactor b ≤ iterLogFactor x + iterLogFactor a := by
    rcases le_total a x with h | h <;> simp [b, max_eq_right h, max_eq_left h]
  omega

end QuasiKernelBounds

/- QuasiKernelBounds.CoveringNumeric -/
set_option autoImplicit false

namespace QuasiKernelBounds

noncomputable abbrev cubeRoot (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

theorem cubeRoot_cube {x : ℝ} (hx : 0 ≤ x) : cubeRoot x ^ 3 = x := by
  rw [show cubeRoot x ^ 3 = x ^ ((1 / 3 : ℝ) * (3 : ℕ)) from
    (Real.rpow_mul_natCast hx (1 / 3) 3).symm]
  norm_num

theorem cubeRoot_sq {x : ℝ} (hx : 0 ≤ x) : cubeRoot x ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [show cubeRoot x ^ 2 = x ^ ((1 / 3 : ℝ) * (2 : ℕ)) from
    (Real.rpow_mul_natCast hx (1 / 3) 2).symm]
  norm_num

theorem cubeRoot_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cubeRoot x :=
  Real.rpow_nonneg hx _

theorem cubeRoot_pos {x : ℝ} (hx : 0 < x) : 0 < cubeRoot x :=
  Real.rpow_pos_of_pos hx _

theorem cubeRoot_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cubeRoot x ≤ cubeRoot y :=
  Real.rpow_le_rpow hx hxy (by norm_num)

theorem one_le_cubeRoot {x : ℝ} (hx : 1 ≤ x) : 1 ≤ cubeRoot x :=
  Real.one_le_rpow hx (by norm_num)

theorem logFactor_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (iterLogFactor x : ℝ) ≤ 4 * Real.sqrt x := by
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have h₁ := iterLogFactor_le_succ_of_le_pow hs
    (le_of_eq (Real.sq_sqrt (zero_le_one.trans hx)).symm)
  have h₂ := iterLogFactor_le_ceil_succ (Real.sqrt x)
  have h₃ : (iterLogFactor x : ℝ) ≤ (⌈Real.sqrt x⌉₊ : ℝ) + 2 := by
    exact_mod_cast (show iterLogFactor x ≤ ⌈Real.sqrt x⌉₊ + 2 by omega)
  have h₄ := Nat.ceil_lt_add_one (Real.sqrt_nonneg x)
  linarith only [h₃,h₄,hs]

/-- If a deletion covers at least the specified fraction of the eligible set,
the cube-root potential drops by the corresponding logarithmic factor. -/
theorem cubeRoot_drop {c : ℝ} (hc : 0 < c) {h r : ℕ} (hh : 0 < h) (hrh : r ≤ h)
    (hCover : c * ((h : ℝ) ^ (2 / 3 : ℝ)) * cubeRoot (iterLogFactor (h : ℝ) : ℝ) ≤ (r : ℝ)) :
    c * cubeRoot (iterLogFactor (h : ℝ) : ℝ) ≤
      3 * (cubeRoot (h : ℝ) - cubeRoot ((h - r : ℕ) : ℝ)) := by
  let X := cubeRoot (h : ℝ)
  let Y := cubeRoot ((h-r : ℕ) : ℝ)
  have hX : 0 < X := cubeRoot_pos (by exact_mod_cast hh)
  have hY : 0 ≤ Y := cubeRoot_nonneg (Nat.cast_nonneg _)
  have hYX : Y ≤ X := cubeRoot_mono (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le h r)
  have hGap : (r : ℝ) ≤ X^2 * (3 * (X-Y)) := by
    have hb : X^2+X*Y+Y^2 ≤ 3*X^2 := by
      have hm := mul_le_mul_of_nonneg_left hYX hX.le
      have hp := pow_le_pow_left₀ hY hYX 2
      nlinarith only [hm,hp]
    have he := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hYX)
    rw [show (X-Y)*(X^2+X*Y+Y^2)=X^3-Y^3 by ring,
      cubeRoot_cube (Nat.cast_nonneg h), cubeRoot_cube (Nat.cast_nonneg (h-r)),
      Nat.cast_sub hrh] at he
    linarith only [he,show (X-Y)*(3*X^2)=X^2*(3*(X-Y)) by ring]
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hX)).mp
  calc
    _ = c * ((h : ℝ) ^ (2 / 3 : ℝ)) * cubeRoot (iterLogFactor (h : ℝ) : ℝ) := by
      rw [← cubeRoot_sq (Nat.cast_nonneg h)]
      unfold X
      ring
    _ ≤ r := hCover
    _ ≤ _ := hGap

/-- Potential for a covering family of a graph of order at most N. -/
noncomputable def coverPotential (c : ℝ) (N h : ℕ) : ℝ :=
  (6 / c) * (cubeRoot (h : ℝ) / cubeRoot (iterLogFactor (N : ℝ) : ℝ) +
    min (cubeRoot (h : ℝ)) (cubeRoot (Real.sqrt (N : ℝ))))

theorem coverPotential_nonneg {c : ℝ} (hc : 0 < c) (N h : ℕ) :
    0 ≤ coverPotential c N h := by
  unfold coverPotential
  positivity

theorem coverPotential_mono {c : ℝ} (hc : 0 < c) (N : ℕ) :
    Monotone (coverPotential c N) := by
  intro h k hhk
  unfold coverPotential
  have h : cubeRoot (h : ℝ) ≤ cubeRoot (k : ℝ) :=
    cubeRoot_mono (Nat.cast_nonneg _) (by exact_mod_cast hhk)
  have hden := cubeRoot_nonneg (Nat.cast_nonneg (iterLogFactor (N : ℝ)))
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right h hden) (min_le_min h le_rfl)) (by positivity)

theorem coverPotential_drop {c : ℝ} (hc : 0 < c) (N : ℕ) {h r : ℕ} (hh : 0 < h)
    (hrh : r ≤ h)
    (hCover : c * ((h : ℝ) ^ (2 / 3 : ℝ)) * cubeRoot (iterLogFactor (h : ℝ) : ℝ) ≤ (r : ℝ)) :
    coverPotential c N (h-r) + 1 ≤ coverPotential c N h := by
  let X := cubeRoot (h : ℝ)
  let Y := cubeRoot ((h-r : ℕ) : ℝ)
  let L := cubeRoot (iterLogFactor (N : ℝ) : ℝ)
  let B := cubeRoot (Real.sqrt (N : ℝ))
  let l := cubeRoot (iterLogFactor (h : ℝ) : ℝ)
  have hL : 0 < L := cubeRoot_pos (by exact_mod_cast iterLogFactor_pos (N : ℝ))
  have hOne : 1 ≤ l := one_le_cubeRoot (by exact_mod_cast iterLogFactor_pos (h : ℝ))
  have hXY : Y ≤ X := cubeRoot_mono (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le h r)
  have hDrop : c*l ≤ 3*(X-Y) := cubeRoot_drop hc hh hrh hCover
  have hc' : 0 < 6/c := by positivity
  change 6/c * (Y/L + min Y B) + 1 ≤ 6/c * (X/L + min X B)
  by_cases hHead : Real.sqrt (N : ℝ) ≤ (h : ℝ)
  · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (N : ℝ)) hHead 2
    rw [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hLog := iterLogFactor_le_succ_of_le_pow hh' hsq
    have hLle : L ≤ 2*l := by
      have hLog' : (iterLogFactor (N : ℝ) : ℝ) ≤ 2 * (iterLogFactor (h : ℝ) : ℝ) := by
        exact_mod_cast (show iterLogFactor (N : ℝ) ≤ 2 * iterLogFactor (h : ℝ) by
          have := iterLogFactor_pos (h : ℝ)
          omega)
      have hcub : L ^ 3 ≤ (2*l)^3 := by
        rw [mul_pow,cubeRoot_cube (Nat.cast_nonneg _),cubeRoot_cube (Nat.cast_nonneg _)]
        have h0 := Nat.cast_nonneg (α := ℝ) (iterLogFactor (h : ℝ))
        nlinarith only [hLog',h0]
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hcub
    have hGap : c * L ≤ 6 * (X-Y) := by
      have h := mul_le_mul_of_nonneg_left hLle hc.le
      nlinarith only [hDrop,h,show c*(2*l)=2*(c*l) by ring]
    have hDiv : c / 6 ≤ X/L - Y/L := by
      rw [← sub_div]
      apply (le_div_iff₀ hL).mpr
      linarith only [hGap,show c / 6 * L = c * L / 6 by ring]
    have hSum : c/6 ≤ (X/L + min X B) - (Y/L + min Y B) := by
      linarith only [hDiv,min_le_min hXY (le_refl B)]
    have hScale := mul_le_mul_of_nonneg_left hSum hc'.le
    have hEq : (6/c)*(c/6) = 1 := by field_simp
    rw [hEq,mul_sub] at hScale
    linarith only [hScale]
  · have hXB : X ≤ B := cubeRoot_mono (Nat.cast_nonneg _) (le_of_not_ge hHead)
    rw [min_eq_left hXB,min_eq_left (hXY.trans hXB)]
    have hGap : c / 6 ≤ X-Y := by
      have ho := mul_le_mul_of_nonneg_left hOne hc.le
      linarith only [hDrop,ho,hc]
    have hSum : c/6 ≤ (X/L + X) - (Y/L + Y) := by
      linarith only [hGap,div_le_div_of_nonneg_right hXY hL.le]
    have hScale := mul_le_mul_of_nonneg_left hSum hc'.le
    have hEq : (6/c)*(c/6) = 1 := by field_simp
    rw [hEq,mul_sub] at hScale
    linarith only [hScale]

theorem coverPotential_bound {c : ℝ} (hc : 0 < c) {N h : ℕ} (hN : 1 ≤ N) (hhN : h ≤ N) :
    coverPotential c N h ≤ (18/c) * cubeRoot ((N : ℝ)/(iterLogFactor (N : ℝ) : ℝ)) := by
  let l : ℝ := iterLogFactor (N : ℝ)
  let B := Real.sqrt (N : ℝ)
  have hl : 0 < l := by dsimp [l]; exact_mod_cast iterLogFactor_pos (N : ℝ)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hX := cubeRoot_mono (Nat.cast_nonneg h) (by exact_mod_cast hhN : (h : ℝ) ≤ N)
  have hL := logFactor_le_four_sqrt hN'
  have hBbound : B ≤ 4*((N : ℝ)/l) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hl).mpr
    have h : l ≤ 4 * B := hL
    have h' := mul_le_mul_of_nonneg_left h hB
    have hSq : B * B = (N : ℝ) := by
      dsimp [B]
      rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [show B*(4*B)=4*(N : ℝ) by rw [← mul_assoc, mul_comm B 4,mul_assoc,hSq]] at h'
    exact h'
  let r := cubeRoot ((N : ℝ)/l)
  have hr : 0 ≤ r := cubeRoot_nonneg (by positivity)
  have hSecond : cubeRoot B ≤ 2*r := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,cubeRoot_cube hB,cubeRoot_cube (by positivity : 0 ≤ (N:ℝ)/l)]
    have hPos : 0 ≤ (N : ℝ)/l := by positivity
    nlinarith only [hBbound,hPos]
  have hFirst : cubeRoot (h : ℝ)/cubeRoot l ≤ r := by
    rw [show r = cubeRoot (N : ℝ) / cubeRoot l from
      Real.div_rpow (Nat.cast_nonneg _) hl.le _]
    exact div_le_div_of_nonneg_right hX (cubeRoot_nonneg hl.le)
  have hSum : cubeRoot (h : ℝ) / cubeRoot l + min (cubeRoot (h : ℝ)) (cubeRoot B) ≤ 3*r := by
    linarith only [hFirst,hSecond,min_le_right (cubeRoot (h : ℝ)) (cubeRoot B)]
  have hScale := mul_le_mul_of_nonneg_left hSum (show 0 ≤ 6/c by positivity)
  simpa only [coverPotential, show (6/c)*(3*r)=(18/c)*r by ring] using hScale

end QuasiKernelBounds

/- QuasiKernelBounds.SpiroRectangle -/
set_option autoImplicit false

namespace QuasiKernelBounds.SpiroCounting

open BorelGraphMission

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A row of pivot quasi-kernels with disjoint arc heads, covered by one quasi-kernel. -/
theorem load_row (D : Digraph V) {r : ℕ}
    (hr : ∀ Q : Finset V, OutwardQuasiKernel D Q →
      ((closedOut D Q) ∩ eligibleVertices D).card ≤ r) (s β : ℕ) :
    ∀ (W : Type v) [Fintype W] [DecidableEq W] (e : W ↪ V), Liftable D e →
      s*r+β ≤ (remaining D e).card →
      ∃ Q : Finset W, OutwardQuasiKernel (embedded D e) Q ∧
        ∃ H : Finset V, H ⊆ (closedOut (embedded D e) Q).map e ∧ H ⊆ remaining D e ∧
          s*β ≤ load D H := by
  classical
  induction s with
  | zero =>
    intro W _ _ e _ _
    obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel (embedded D e)
    exact ⟨Q,hQ,∅,Finset.empty_subset _,Finset.empty_subset _,by simp⟩
  | succ s ih =>
    intro W _ _ e hLift hBudget
    let E := embedded D e
    obtain ⟨I,hI,hImax⟩ := exists_maximal_kernel E
    obtain ⟨P,hP,hIP⟩ := hLift I hI
    have hIEligible := hIP.trans (subset_eligibleVertices D P hP)
    have hDelete := remaining_residual_le_loss D e hLift hr I hI
    have hChild : s*r+β ≤ (remaining D (residualEmbedding D e I)).card := by
      rw [Nat.succ_mul] at hBudget
      omega
    have hLiftChild := liftable_residual D e hLift I hI.1
    obtain ⟨T,hT,H,hHT,hHR,hH⟩ :=
      ih (Residual D e I) (residualEmbedding D e I) hLiftChild hChild
    obtain ⟨Q,hQ,hTQ,hIQ⟩ := liftQuasiKernel E I hI.1 T hT
    have hHI : H ⊆ remaining D e \ (closedOut E I).map e := by
      exact (remaining_residual D e I) ▸ hHR
    have hIMap : I.map e ⊆ (closedOut E I).map e :=
      Finset.map_subset_map.mpr (subset_closedOut E I)
    have hDis : Disjoint (I.map e) H := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp (hHI hy)).2 (hIMap hx)
    have hILoad : β ≤ load D (I.map e) :=
      (by omega : β ≤ (remaining D (residualEmbedding D e I)).card).trans
        (load_pivot_ge_remaining D e I hImax hIEligible)
    have hHClosed : H ⊆ (closedOut E Q).map e := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp (hHT hx)
      refine Finset.mem_map.mpr ⟨z.val,(mem_closedOut _ _ _).mpr ?_,rfl⟩
      rcases (mem_closedOut _ _ _).mp hz with hzT | ⟨y,hyT,hyz⟩
      · exact Or.inl (hTQ (Finset.mem_map.mpr ⟨z,hzT,rfl⟩))
      · exact Or.inr ⟨y.val,hTQ (Finset.mem_map.mpr ⟨y,hyT,rfl⟩),hyz⟩
    have hIRemaining : I.map e ⊆ remaining D e := by
      intro x hx
      exact Finset.mem_inter.mpr
        ⟨Finset.map_subset_map.mpr (Finset.subset_univ I) hx,hIEligible hx⟩
    refine ⟨Q,hQ,I.map e ∪ H,Finset.union_subset (Finset.map_subset_map.mpr hIQ) hHClosed,
      Finset.union_subset hIRemaining (hHI.trans Finset.sdiff_subset),?_⟩
    rw [load_union D hDis,Nat.succ_mul]
    omega

/-- The rows have disjoint heads because each earlier row is removed before the next. -/
theorem load_rectangle (D : Digraph V) {r : ℕ}
    (hr : ∀ Q : Finset V, OutwardQuasiKernel D Q →
      ((closedOut D Q) ∩ eligibleVertices D).card ≤ r) (k s β : ℕ) :
    ∀ (W : Type v) [Fintype W] [DecidableEq W] (e : W ↪ V), Liftable D e →
      (k+s)*r+β ≤ (remaining D e).card →
      ∃ H : Finset V, H ⊆ remaining D e ∧ k*(s*β) ≤ load D H := by
  classical
  induction k with
  | zero =>
    intro W _ _ e _ _
    exact ⟨∅,Finset.empty_subset _,by simp⟩
  | succ k ih =>
    intro W _ _ e hLift hBudget
    have hRowBudget : s*r+β ≤ (remaining D e).card := by
      rw [Nat.add_mul] at hBudget
      omega
    obtain ⟨Q,hQ,P,hPQ,hPR,hP⟩ := load_row D hr s β W e hLift hRowBudget
    have hLoss := remaining_residual_le_loss D e hLift hr Q hQ
    have hChildBudget : (k+s)*r+β ≤ (remaining D (residualEmbedding D e Q)).card := by
      rw [show k.succ+s = (k+s)+1 by omega, Nat.add_mul,one_mul] at hBudget
      omega
    obtain ⟨H,hHR,hH⟩ :=
      ih (Residual D e Q) (residualEmbedding D e Q) (liftable_residual D e hLift Q hQ.1) hChildBudget
    have hH' : H ⊆ remaining D e \ (closedOut (embedded D e) Q).map e := by
      exact (remaining_residual D e Q) ▸ hHR
    have hDis : Disjoint P H := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp (hH' hy)).2 (hPQ hx)
    refine ⟨P ∪ H,Finset.union_subset hPR (hH'.trans Finset.sdiff_subset),?_⟩
    rw [load_union D hDis,Nat.succ_mul]
    omega

private theorem load_at_most (D : Digraph V) {r : ℕ}
    (hr : ∀ Q : Finset V, OutwardQuasiKernel D Q →
      ((closedOut D Q) ∩ eligibleVertices D).card ≤ r) (H : Finset V) :
    load D H ≤ r*(eligibleVertices D).card := by
  classical
  apply (load_le_total _ _).trans
  apply poolArcs_card_le
  intro x hx
  obtain ⟨T,hT,hxT⟩ := (mem_eligibleVertices D x).mp hx
  apply (Finset.card_le_card ?_).trans (hr T hT)
  intro y hy
  have h : y ∈ eligibleVertices D ∧ D.Arc x y := Finset.mem_filter.mp hy
  exact Finset.mem_inter.mpr ⟨(mem_closedOut _ _ _).mpr (Or.inr ⟨x,hxT,h.2⟩),h.1⟩

private theorem rectangle_numeric {h r : ℕ} (hh : 0 < h) (hr : 0 < r)
    (hv : ∀ k β : ℕ, (k+k)*r+β ≤ h → k*(k*β) ≤ r*h) :
    (h : ℝ)^2 ≤ 512 * (r : ℝ)^3 := by
  have hhr : 0 < (h:ℝ) := by exact_mod_cast hh
  have hrr : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrr' : 0 < (r:ℝ) := zero_lt_one.trans_le hrr
  by_cases hSmall : h < 4*r
  · have hb : (h:ℝ) ≤ 4*(r:ℝ) := by exact_mod_cast hSmall.le
    have hsq := pow_le_pow_left₀ hhr.le hb 2
    have hcube := mul_le_mul_of_nonneg_right hrr (sq_nonneg (r:ℝ))
    nlinarith only [hsq,hcube,sq_nonneg (r:ℝ)]
  let k := h / (4*r)
  let β := h - (k+k)*r
  have hk₀ : 0 < k := Nat.div_pos (Nat.le_of_not_gt hSmall) (by positivity)
  have hkLow : k*(4*r) ≤ h := Nat.div_mul_le_self _ _
  have hkHigh : h < (k+1)*(4*r) := by
    have hh' := Nat.div_lt_iff_lt_mul (x := h) (y := k+1) (show 0 < 4*r by positivity)
    exact hh'.mp (show h/(4*r) < k+1 by exact Nat.lt_succ_self k)
  have hkr : (k+k)*r ≤ h := by nlinarith only [hkLow]
  have hβ : h ≤ 2*β := by
    have hh' : β + (k+k)*r = h := Nat.sub_add_cancel hkr
    nlinarith only [hh',hkLow]
  have hBudget : (k+k)*r+β ≤ h := by omega
  have hbound := hv k β hBudget
  have hkk : k*k ≤ 2*r := by
    apply Nat.le_of_not_gt
    intro hcontra
    have hm := Nat.mul_lt_mul_of_pos_right hcontra hh
    have hβ' := Nat.mul_le_mul_left (k*k) hβ
    nlinarith only [hm,hβ',hbound]
  have hUpper : h ≤ 8*r*k := by nlinarith only [hkHigh,Nat.mul_le_mul_right (4*r) (show 1 ≤ k from hk₀)]
  have hUpper' : (h:ℝ) ≤ 8*(r:ℝ)*(k:ℝ) := by exact_mod_cast hUpper
  have hkk' : (k:ℝ)^2 ≤ 2*(r:ℝ) := by rw [pow_two]; exact_mod_cast hkk
  have hs := pow_le_pow_left₀ hhr.le hUpper' 2
  have hs' := mul_le_mul_of_nonneg_left hkk' (sq_nonneg (r:ℝ))
  nlinarith only [hs,hs',mul_nonneg (sq_nonneg (r:ℝ)) hrr'.le]

/-- Spiro's eligible-coverage bound, with the stated constant. -/
theorem spiroEligible (D : Digraph V) [Nonempty V] :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      (1/8 : ℝ) * ((eligibleVertices D).card:ℝ)^(2/3:ℝ) ≤
        (((closedOut D Q) ∩ eligibleVertices D).card : ℝ) := by
  classical
  obtain ⟨Q,hQ,hMax⟩ := exists_max_eligible_coverage D
  let r := ((closedOut D Q) ∩ eligibleVertices D).card
  let h := (eligibleVertices D).card
  have hr : 0 < r := by
    apply Finset.card_pos.mpr
    obtain ⟨x,hx⟩ := quasiKernel_nonempty D Q hQ
    exact ⟨x,Finset.mem_inter.mpr ⟨subset_closedOut D Q hx,subset_eligibleVertices D Q hQ hx⟩⟩
  have hh : 0 < h := hr.trans_le (Finset.card_le_card Finset.inter_subset_right)
  have hRefl : Liftable D (Function.Embedding.refl V) := by
    intro T hT
    exact ⟨T,hT,by simp⟩
  have hFull : remaining D (Function.Embedding.refl V) = eligibleVertices D := by
    simp [remaining]
  have hcount :=
    rectangle_numeric hh hr (fun k β hb => by
      obtain ⟨H,_,hLoad⟩ := load_rectangle D hMax k k β V (Function.Embedding.refl V) hRefl
        (by rw [hFull]; exact hb)
      exact hLoad.trans (load_at_most D hMax H))
  refine ⟨Q,hQ,?_⟩
  change (1/8:ℝ) * (h:ℝ)^(2/3:ℝ) ≤ (r:ℝ)
  rw [← cubeRoot_sq (Nat.cast_nonneg h)]
  apply (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg r) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,pow_right_comm (cubeRoot (h:ℝ)) 2 3,cubeRoot_cube (Nat.cast_nonneg h)]
  norm_num
  linarith only [hcount]

end QuasiKernelBounds.SpiroCounting

/- QuasiKernelBounds.KernelExchange -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A minimum quasi-kernel exists in a finite digraph. -/
theorem exists_minimum_quasiKernel (D : Digraph V) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      ∀ T : Finset V, OutwardQuasiKernel D T → Q.card ≤ T.card := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter (OutwardQuasiKernel D)
  obtain ⟨T,hT⟩ := existsOutwardQuasiKernel D
  have hne : candidates.Nonempty := ⟨T, by simp [candidates,hT]⟩
  obtain ⟨Q,hQ,hMin⟩ := candidates.exists_min_image Finset.card hne
  exact ⟨Q,(Finset.mem_filter.mp hQ).2,fun R hR => hMin R (by simp [candidates,hR])⟩

private theorem twice_mono (D : Digraph V) {P Q : Finset V} (hPQ : P ⊆ Q) :
    closedOut D (closedOut D P) ⊆ closedOut D (closedOut D Q) :=
  closedOut_mono D (closedOut_mono D hPQ)

/-- Compare the cardinality of a smallest quasi-kernel with a covering family
on the induced subgraph of vertices at distance two. -/
theorem minimumKernel_exchange (D : Digraph V) (hSource : SourceFree D)
    (Q : Finset V) (hQ : OutwardQuasiKernel D Q)
    (hMin : ∀ T : Finset V, OutwardQuasiKernel D T → Q.card ≤ T.card)
    (t : ℕ) (T : Fin t → Finset {x : V // x ∉ closedOut D Q})
    (hT : ∀ i, OutwardQuasiKernel (D.induce {x | x ∉ closedOut D Q}) (T i))
    (hCover : ∀ x : {x : V // x ∉ closedOut D Q},
      ∃ i, x ∈ closedOut (D.induce {x | x ∉ closedOut D Q}) (T i)) :
    Fintype.card V ≤ 2 * (Fintype.card V - Q.card) + (Fintype.card V - Q.card) * t := by
  classical
  let A := closedOut D Q \ Q
  let F : Set V := {x | x ∉ closedOut D Q}
  let e := subtypeEmbedding (· ∈ F)
  let j := Fintype.card V - Q.card
  have hPredA (x : A) : ∃ q ∈ Q, D.Arc q x.val := by
    rcases (mem_closedOut _ _ _).mp (Finset.mem_sdiff.mp x.property).1 with h | h
    · exact ((Finset.mem_sdiff.mp x.property).2 h).elim
    · exact h
  choose pred hPredQ hPredArc using hPredA
  let Q₁ : Finset V := Finset.univ.image pred
  let Q₂ := Q \ Q₁
  have hQ₁Q : Q₁ ⊆ Q := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
    exact hPredQ x
  have hAcard : A.card ≤ j := by
    exact Finset.card_le_card (t := Finset.univ \ Q) (fun _ hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩) |>.trans
        (by simp [j,Finset.card_sdiff_of_subset])
  have hQ₁card : Q₁.card ≤ j := calc
    _ ≤ Fintype.card A := Finset.card_image_le.trans_eq Finset.card_univ
    _ ≤ _ := by simpa only [Fintype.card_coe] using hAcard
  have hPart : Q₂.card + Q₁.card = Q.card := Finset.card_sdiff_add_card_eq_card hQ₁Q
  have hCoverA : A ⊆ closedOut D Q₁ := by
    intro x hx
    let a : A := ⟨x,hx⟩
    exact (mem_closedOut _ _ _).mpr
      (Or.inr ⟨pred a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, hPredArc a⟩)
  have hQFar {q x : V} (hq : q ∈ Q) (hx : x ∈ F) : ¬ D.Arc q x :=
    fun h => hx ((mem_closedOut _ _ _).mpr (Or.inr ⟨q,hq,h⟩))
  have hOutside (x : V) (hx : x ∉ Q) : x ∈ closedOut D (closedOut D Q₁) := by
    by_cases h : x ∈ closedOut D Q
    · exact subset_closedOut _ _ (hCoverA (Finset.mem_sdiff.mpr ⟨h,hx⟩))
    · rcases (mem_closedOut _ _ _).mp (hQ.2 x) with hx' | ⟨y,hy,hyx⟩
      · exact (h hx').elim
      · have hyn : y ∉ Q := fun hyQ => hQFar hyQ h hyx
        exact (mem_closedOut _ _ _).mpr (Or.inr ⟨y,
          hCoverA (Finset.mem_sdiff.mpr ⟨hy,hyn⟩), hyx⟩)
  have hPredFar (q : V) (hq : q ∈ Q₂) : ∃ x ∈ F, D.Arc x q := by
    obtain ⟨x,hxq⟩ := hSource q
    have hq' := (Finset.mem_sdiff.mp hq).1
    have hx : x ∉ Q := fun h => hQ.1 h hq' hxq
    refine ⟨x,?_ ,hxq⟩
    intro hxC
    let Q' := Q.erase q
    have hSub : Q₁ ⊆ Q' := by
      intro y hy
      exact Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hy),hQ₁Q hy⟩
    have hNew : OutwardQuasiKernel D Q' := by
      refine ⟨fun _ _ hy hz h => hQ.1 (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hz) h,
        fun y => ?_⟩
      by_cases hy : y ∈ Q
      · by_cases h : y = q
        · subst y
          exact (mem_closedOut _ _ _).mpr (Or.inr ⟨x,
            closedOut_mono D hSub (hCoverA (Finset.mem_sdiff.mpr ⟨hxC,hx⟩)),hxq⟩)
        · exact subset_closedOut _ _ (subset_closedOut _ _ (Finset.mem_erase.mpr ⟨h,hy⟩))
      · exact twice_mono D hSub (hOutside y hy)
    exact (not_lt_of_ge (hMin Q' hNew)) (Finset.card_erase_lt_of_mem hq')
  let R (i : Fin t) := (T i).map e
  let C (i : Fin t) := Q₂ ∩ closedOut D (closedOut D (R i))
  have hC (i : Fin t) : (C i).card ≤ (T i).card := by
    let R' := R i
    let C' := C i
    let S := R' ∪ ((Q₂ \ C') ∪ (Q₁ \ closedOut D R'))
    have hRsub : R' ⊆ S := Finset.subset_union_left
    have hQR : (Q₂ \ C') ∪ (Q₁ \ closedOut D R') ⊆ Q := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
      · exact hQ₁Q (Finset.mem_sdiff.mp hx).1
    have hI : D.IsIndependent (S : Set V) := by
      intro x y hx hy hxy
      change x ∈ S at hx
      change y ∈ S at hy
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
        exact (hT i).1 ha hb hxy
      · have hOne := (mem_closedOut D R' y).mpr (Or.inr ⟨x,hx,hxy⟩)
        rcases Finset.mem_union.mp hy with hy | hy
        · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr
            ⟨(Finset.mem_sdiff.mp hy).1,subset_closedOut _ _ hOne⟩)
        · exact (Finset.mem_sdiff.mp hy).2 hOne
      · obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
        exact hQFar (hQR hx) b.property hxy
      · exact hQ.1 (hQR hx) (hQR hy) hxy
    have hQ₁Cover : Q₁ ⊆ closedOut D S := by
      intro x hx
      by_cases h : x ∈ closedOut D R'
      · exact closedOut_mono D hRsub h
      · exact subset_closedOut _ _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)))
    have hReach : ∀ y : V, y ∈ closedOut D (closedOut D S) := by
      intro y
      by_cases hF : y ∈ F
      · let z : F := ⟨y,hF⟩
        have hz := (hT i).2 z
        have h1 := closedOut_induce_map D F (closedOut (D.induce F) (T i))
          (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
        have h2 := closedOut_induce_map D F (T i)
        exact closedOut_mono D (h2.trans (closedOut_mono D hRsub)) h1
      · by_cases hQy : y ∈ Q
        · by_cases hQ₁y : y ∈ Q₁
          · exact subset_closedOut _ _ (hQ₁Cover hQ₁y)
          · have h2 : y ∈ Q₂ := Finset.mem_sdiff.mpr ⟨hQy,hQ₁y⟩
            by_cases hCy : y ∈ C'
            · exact twice_mono D hRsub (Finset.mem_inter.mp hCy).2
            · exact subset_closedOut _ _ (subset_closedOut _ _
                (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2,hCy⟩))))
        · have hyC : y ∈ closedOut D Q := not_not.mp hF
          exact closedOut_mono D hQ₁Cover (hCoverA (Finset.mem_sdiff.mpr ⟨hyC,hQy⟩))
    have hCount : S.card ≤ (T i).card + ((Q₂.card - C'.card) + Q₁.card) := by
      refine (Finset.card_union_le _ _).trans ?_
      have hClose := Finset.card_union_le (Q₂ \ C') (Q₁ \ closedOut D R')
      have hSdiff : (Q₂ \ C').card = Q₂.card - C'.card :=
        Finset.card_sdiff_of_subset Finset.inter_subset_left
      have hLe : (Q₁ \ closedOut D R').card ≤ Q₁.card := Finset.card_le_card Finset.sdiff_subset
      change R'.card + ((Q₂ \ C') ∪ (Q₁ \ closedOut D R')).card ≤ _
      have hR' : R'.card = (T i).card := Finset.card_map _
      rw [hR']
      exact Nat.add_le_add_left
        ((hClose.trans (Nat.add_le_add_left hLe _)).trans_eq (by rw [hSdiff])) _
    have hMin' := hMin S ⟨hI,hReach⟩
    have hSub : C'.card ≤ Q₂.card := Finset.card_le_card Finset.inter_subset_left
    change C'.card ≤ (T i).card
    have hJoin := hMin'.trans hCount
    omega
  have hCover₂ : Q₂ ⊆ Finset.univ.biUnion C := by
    intro q hq
    obtain ⟨x,hx,hxq⟩ := hPredFar q hq
    obtain ⟨i,hi⟩ := hCover ⟨x,hx⟩
    have hx' : x ∈ closedOut D (R i) :=
      closedOut_induce_map D F (T i) (Finset.mem_map.mpr ⟨⟨x,hx⟩,hi,rfl⟩)
    have hq' := (mem_closedOut _ _ _).mpr (Or.inr ⟨x,hx',hxq⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hq,hq'⟩⟩
  have hFcard : Fintype.card F ≤ j := by
    change Fintype.card {x : V // x ∉ closedOut D Q} ≤ j
    rw [complement_closedOut_card, Finset.card_compl]
    exact Nat.sub_le_sub_left (Finset.card_le_card (subset_closedOut D Q)) _
  have hQ₂card : Q₂.card ≤ j * t := by
    calc
      _ ≤ (Finset.univ.biUnion C).card := Finset.card_le_card hCover₂
      _ ≤ ∑ i, (C i).card := Finset.card_biUnion_le
      _ ≤ ∑ i, (T i).card := Finset.sum_le_sum fun i _ => hC i
      _ ≤ ∑ _i : Fin t, j :=
        Finset.sum_le_sum fun i _ => (Finset.card_le_univ (T i)).trans hFcard
      _ = _ := by simp [Nat.mul_comm]
  have hUpper : Q.card ≤ Fintype.card V := Finset.card_le_univ Q
  dsimp [j] at hQ₁card hQ₂card
  omega

theorem omitted_pos_of_sourceFree (D : Digraph V) [Nonempty V]
    (hSource : SourceFree D) (Q : Finset V) (hQ : OutwardQuasiKernel D Q) :
    0 < Fintype.card V - Q.card := by
  apply Nat.sub_pos_of_lt
  apply (Finset.card_lt_iff_ne_univ Q).mpr
  intro hU
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y,hyx⟩ := hSource x
  rw [hU] at hQ
  exact hQ.1 (Finset.mem_univ y) (Finset.mem_univ x) hyx

end QuasiKernelBounds

/- QuasiKernelBounds.Spiro -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The eligible-coverage bound gives a family of at most 24 times the cube root
of the order, whose closed out-neighborhoods cover the graph. -/
theorem spiroCoveringFamily (D : Digraph V) :
    ∃ (k : ℕ) (Q : Fin k → Finset V), (k : ℝ) ≤ 24*cubeRoot (Fintype.card V : ℝ) ∧
      IsCoveringFamily D Q := by
  classical
  let score (h : ℕ) := 24*cubeRoot (h : ℝ)
  have hNonneg (h : ℕ) : 0 ≤ score h :=
    mul_nonneg (by norm_num) (cubeRoot_nonneg (Nat.cast_nonneg _))
  have hMono : Monotone score := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left
      (cubeRoot_mono (Nat.cast_nonneg a) (by exact_mod_cast hab)) (by norm_num)
  have hChoose (W : Type u) [Fintype W] [DecidableEq W] (_hW : Fintype.card W ≤ Fintype.card V)
      (hNe : Nonempty W) (E : Digraph W) (_ : True) :
      ∃ Q : Finset W, OutwardQuasiKernel E Q ∧
        score ((eligibleVertices E).card - ((closedOut E Q) ∩ eligibleVertices E).card) + 1 ≤
          score (eligibleVertices E).card := by
    letI : Nonempty W := hNe
    obtain ⟨Q,hQ,hCover⟩ := SpiroCounting.spiroEligible E
    let h := (eligibleVertices E).card
    let r := ((closedOut E Q) ∩ eligibleVertices E).card
    let l := cubeRoot (iterLogFactor (h : ℝ) : ℝ)
    have hl : 0 < l := cubeRoot_pos (by exact_mod_cast iterLogFactor_pos (h:ℝ))
    have hh : 0 < h := Finset.card_pos.mpr
      ((quasiKernel_nonempty E Q hQ).mono (subset_eligibleVertices E Q hQ))
    have hrh : r ≤ h := Finset.card_le_card Finset.inter_subset_right
    have hc : 0 < (1/8:ℝ)/l := div_pos (by norm_num) hl
    have hNorm : (1/8:ℝ)/l * l = 1/8 := div_mul_cancel₀ _ hl.ne'
    have hDrop := cubeRoot_drop hc hh hrh
      (hCover := by
        change (1/8:ℝ)/l * (h:ℝ)^(2/3:ℝ) * l ≤ (r:ℝ)
        calc
          _ = ((1/8:ℝ)/l*l) * (h:ℝ)^(2/3:ℝ) := by ring
          _ ≤ _ := by rw [hNorm]; exact hCover)
    change (1/8:ℝ)/l*l ≤ 3*(cubeRoot (h:ℝ)-cubeRoot ((h-r:ℕ):ℝ)) at hDrop
    rw [hNorm] at hDrop
    refine ⟨Q,hQ,?_⟩
    change 24*cubeRoot ((h-r:ℕ):ℝ)+1 ≤ 24*cubeRoot (h:ℝ)
    linarith only [hDrop]
  obtain ⟨k,Q,hk,hQ⟩ := coveringFamily_of_potential_of_property (Fintype.card V) score
    hNonneg hMono (fun _ => True) (fun _ _ _ _ => trivial) hChoose D trivial le_rfl
  exact ⟨k,Q,hk.trans (hMono (Finset.card_le_univ _)),hQ⟩

private theorem spiro_large {n : ℕ} (hn : 0 < n) (D : Digraph (Fin n)) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1/64:ℝ) * (n:ℝ)^(2/3:ℝ) ≤ ((closedOut D Q).card:ℝ) := by
  classical
  obtain ⟨k,T,hk,hT,hCov⟩ := spiroCoveringFamily D
  obtain ⟨i,_⟩ := hCov ⟨0,hn⟩
  have hNe : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i,Finset.mem_univ _⟩
  obtain ⟨j,_,hJ⟩ := (Finset.univ : Finset (Fin k)).exists_max_image
    (fun i => (closedOut D (T i)).card) hNe
  let m := (closedOut D (T j)).card
  have hCard : n ≤ k*m := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (Finset.univ.biUnion (fun i => closedOut D (T i))).card := by
        apply Finset.card_le_card
        intro x _
        obtain ⟨i,hi⟩ := hCov x
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
      _ ≤ ∑ i, (closedOut D (T i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, m := Finset.sum_le_sum hJ
      _ = _ := by simp
  let X := cubeRoot (n:ℝ)
  have hX : 0 < X := cubeRoot_pos (by exact_mod_cast hn)
  have hBound : (n:ℝ) ≤ (24*X)*(m:ℝ) := by
    have hCard' : (n:ℝ) ≤ (k:ℝ)*(m:ℝ) := by exact_mod_cast hCard
    exact hCard'.trans (mul_le_mul_of_nonneg_right (by simpa only [Fintype.card_fin] using hk)
      (Nat.cast_nonneg m))
  have hPow : X^2 ≤ 24*(m:ℝ) := by
    apply (mul_le_mul_iff_of_pos_left hX).mp
    calc
      X*X^2 = X^3 := by ring
      _ = (n:ℝ) := cubeRoot_cube (Nat.cast_nonneg n)
      _ ≤ (24*X)*(m:ℝ) := hBound
      _ = _ := by ring
  refine ⟨T j,hT j,?_⟩
  rw [← cubeRoot_sq (Nat.cast_nonneg n)]
  change (1/64:ℝ)*X^2 ≤ (m:ℝ)
  linarith only [hPow,Nat.cast_nonneg (α := ℝ) m]

private theorem spiro_small {n : ℕ} (hn : 0 < n) (D : Digraph (Fin n))
    (hSource : SourceFree D) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1/768:ℝ) * (n:ℝ)^(3/4:ℝ) ≤ (n:ℝ)-(Q.card:ℝ) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨Q,hQ,hMin⟩ := exists_minimum_quasiKernel D
  let j := n-Q.card
  have hj : 0 < j := by simpa only [Fintype.card_fin] using omitted_pos_of_sourceFree D hSource Q hQ
  let R : Set (Fin n) := {x | x ∉ closedOut D Q}
  obtain ⟨k,T,hk,hT,hCov⟩ := spiroCoveringFamily (D.induce R)
  have hCard : n ≤ 2*j+j*k := by
    simpa only [Fintype.card_fin,j] using minimumKernel_exchange D hSource Q hQ hMin k T hT hCov
  have hR : Fintype.card R ≤ j := by
    change Fintype.card {x : Fin n // x ∉ closedOut D Q} ≤ n-Q.card
    rw [complement_closedOut_card,Finset.card_compl,Fintype.card_fin]
    exact Nat.sub_le_sub_left (Finset.card_le_card (subset_closedOut D Q)) _
  let X := cubeRoot (j:ℝ)
  have hX : 1 ≤ X := one_le_cubeRoot (by exact_mod_cast hj)
  have hkB : (k:ℝ) ≤ 24*X := hk.trans (mul_le_mul_of_nonneg_left
    (cubeRoot_mono (Nat.cast_nonneg _) (by exact_mod_cast hR)) (by norm_num))
  have hBound : (n:ℝ) ≤ 26*(j:ℝ)*X := by
    have hCard' : (n:ℝ) ≤ 2*(j:ℝ)+(j:ℝ)*(k:ℝ) := by exact_mod_cast hCard
    have hm := mul_le_mul_of_nonneg_left hkB (Nat.cast_nonneg j)
    have hxj := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg j)
    nlinarith only [hCard',hm,hxj]
  have hCube := pow_le_pow_left₀ (Nat.cast_nonneg n) hBound 3
  rw [mul_pow,mul_pow,cubeRoot_cube (Nat.cast_nonneg j)] at hCube
  have hRpow : ((n:ℝ)^(3/4:ℝ))^4 = (n:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  refine ⟨Q,hQ,?_⟩
  rw [← Nat.cast_sub (show Q.card ≤ n from by simpa using Finset.card_le_univ Q)]
  change (1/768:ℝ) * (n:ℝ)^(3/4:ℝ) ≤ (j:ℝ)
  apply (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg j) (by decide : 4 ≠ 0)).mp
  rw [mul_pow,hRpow]
  norm_num at hCube ⊢
  nlinarith only [hCube,show 0 ≤ (j:ℝ)^4 by positivity]

/-- Spiro's stated power bounds for both quasi-kernel conjectures. -/
theorem spiroBounds (n : ℕ) (D : Digraph (Fin n)) :
    (∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1 / 64 : ℝ) * Real.rpow (n : ℝ) (2 / 3 : ℝ) ≤ ((closedOut D Q).card : ℝ)) ∧
    (SourceFree D → ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1 / 768 : ℝ) * Real.rpow (n : ℝ) (3 / 4 : ℝ) ≤ (n : ℝ) - (Q.card : ℝ)) := by
  by_cases hn : 0 < n
  · exact ⟨spiro_large hn D,spiro_small hn D⟩
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel D
    have hCard : Q.card = 0 := by
      have h := Finset.card_le_univ Q
      simpa using h
    exact ⟨⟨Q,hQ,by norm_num [Real.zero_rpow]⟩,fun _ =>
      ⟨Q,hQ,by norm_num [hCard, Real.zero_rpow]⟩⟩

end QuasiKernelBounds

open QuasiKernelBounds BorelGraphMission

theorem solution (n : ℕ) (D : Digraph (Fin n)) :
    (∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1 / 64 : ℝ) * Real.rpow (n : ℝ) (2 / 3 : ℝ) ≤ ((closedOut D Q).card : ℝ)) ∧
    (SourceFree D → ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1 / 768 : ℝ) * Real.rpow (n : ℝ) (3 / 4 : ℝ) ≤ (n : ℝ) - (Q.card : ℝ)) := by
  exact QuasiKernelBounds.spiroBounds n D

#print axioms solution
