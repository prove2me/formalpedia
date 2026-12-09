-- Prove2me | solution 1 for QuasiKernelBounds.coveringFamily
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-09T02:22:02.719149+00:00
-- url     : https://prove2.me/submissions/18ef47ea-f20d-4fa2-848b-2c8252896f70

import Theorems.hex_41.hex_c4.Thm_QuasiKernelBounds_forwardSetMean
import Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Definitions.hex_5b.hex_14.Def_QuasiKernelBoundsForward
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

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
theorem coveringFamily_of_potential (N : ℕ) (score : ℕ → ℝ)
    (hNonneg : ∀ m, 0 ≤ score m) (hMono : Monotone score)
    (hChoose : ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W ≤ N →
      Nonempty W → ∀ E : Digraph W, IsOriented E →
        ∃ Q : Finset W, OutwardQuasiKernel E Q ∧
          score ((eligibleVertices E).card - ((closedOut E Q) ∩ eligibleVertices E).card) + 1 ≤
            score (eligibleVertices E).card)
    (D : Digraph V) (hD : IsOriented D) (hV : Fintype.card V ≤ N) :
    ∃ (k : ℕ) (Q : Fin k → Finset V), (k : ℝ) ≤ score (eligibleVertices D).card ∧
      IsCoveringFamily D Q := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W],
      Fintype.card W = n → n ≤ N → ∀ E : Digraph W, IsOriented E →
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
      have hOriented : IsOriented (E.induce R) := fun {x y} => hE (x := x.val) (y := y.val)
      obtain ⟨k,T,hk,hT,hCover⟩ := ih _ hR R rfl (hR.le.trans hn) (E.induce R) hOriented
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

/- QuasiKernelBounds.MainFromFamily -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

universe u

/-- The bound on the number of quasi-kernels needed for one-step coverage. -/
def CoveringFamilyBound (C : ℝ) : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → n ≤ N → ∀ D : Digraph (Fin n),
    ∃ (k : ℕ) (Q : Fin k → Finset (Fin n)),
      (k : ℝ) ≤ C * cubeRoot ((N : ℝ) / (iterLogFactor (N : ℝ) : ℝ)) ∧
      IsCoveringFamily D Q

/-- The main pair of asymptotic bounds, with separate quasi-kernel witnesses. -/
def IteratedLogarithmBounds : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ D : Digraph (Fin n),
      (∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
        c₁ * Real.rpow (n : ℝ) (2 / 3 : ℝ) *
          Real.rpow (iterLogFactor (n : ℝ) : ℝ) (1 / 3 : ℝ) ≤
          ((closedOut D Q).card : ℝ)) ∧
      (SourceFree D → ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
        c₂ * Real.rpow (n : ℝ) (3 / 4 : ℝ) *
          Real.rpow (iterLogFactor (n : ℝ) : ℝ) (1 / 4 : ℝ) ≤
          (n : ℝ) - (Q.card : ℝ))

theorem coveringFamily_for_fintype {C : ℝ} (hC : CoveringFamilyBound C)
    {V : Type u} [Fintype V] (D : Digraph V) {N : ℕ} (hN : 1 ≤ N) (hV : Fintype.card V ≤ N) :
    ∃ (k : ℕ) (Q : Fin k → Finset V),
      (k : ℝ) ≤ C * cubeRoot ((N : ℝ) / (iterLogFactor (N : ℝ) : ℝ)) ∧
      IsCoveringFamily D Q := by
  let e := (Fintype.equivFin V).symm
  obtain ⟨k,T,hk,hT,hCover⟩ := hC N _ hN hV (relabel e D)
  refine ⟨k,fun i => (T i).map e.toEmbedding,hk,fun i => (quasiKernel_relabel_iff e D _).mp (hT i),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨i,hi⟩ := hCover y
  exact ⟨i,(closedOut_map_relabel e D (T i)) ▸ (mem_map_relabel e _ _).mpr hi⟩

private theorem large_from_cover {C : ℝ} (hC : 0 < C) (hFam : CoveringFamilyBound C)
    {n : ℕ} (hn : 1 ≤ n) (D : Digraph (Fin n)) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1/C) * ((n : ℝ) ^ (2 / 3 : ℝ)) * cubeRoot (iterLogFactor (n : ℝ) : ℝ) ≤
        ((closedOut D Q).card : ℝ) := by
  classical
  obtain ⟨k,T,hk,hT,hCover⟩ := hFam n n hn le_rfl D
  obtain ⟨i,hi⟩ := hCover ⟨0,hn⟩
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i,Finset.mem_univ i⟩
  obtain ⟨j,_,hJ⟩ := (Finset.univ : Finset (Fin k)).exists_max_image
    (fun i => (closedOut D (T i)).card) hne
  let m := (closedOut D (T j)).card
  have hCard : n ≤ k*m := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (Finset.univ.biUnion (fun i => closedOut D (T i))).card := by
        apply Finset.card_le_card
        intro x _
        obtain ⟨i,hi⟩ := hCover x
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
      _ ≤ ∑ i, (closedOut D (T i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, m := Finset.sum_le_sum hJ
      _ = _ := by simp
  let l : ℝ := iterLogFactor (n : ℝ)
  let R := cubeRoot ((n : ℝ)/l)
  have hl : 0 < l := by dsimp [l]; exact_mod_cast iterLogFactor_pos (n : ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < R := cubeRoot_pos (div_pos hn' hl)
  have hCard' : (n : ℝ) ≤ (k : ℝ) * m := by exact_mod_cast hCard
  have hb : (n : ℝ) ≤ (m : ℝ) * (C * R) := by
    have h := hCard'.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg m))
    simpa only [mul_comm] using h
  refine ⟨T j,hT j,?_⟩
  apply (mul_le_mul_iff_of_pos_right (mul_pos hC hR)).mp
  have hRoot : ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot (n : ℝ) = (n : ℝ) := by
    change (n : ℝ) ^ (2/3 : ℝ) * (n : ℝ) ^ (1/3 : ℝ) = _
    rw [← Real.rpow_add hn', show (2/3 : ℝ) + 1/3 = 1 by norm_num, Real.rpow_one]
  have hBalance : ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot l * R = (n : ℝ) := by
    rw [show R = cubeRoot (n : ℝ) / cubeRoot l from Real.div_rpow hn'.le hl.le _]
    have hne : cubeRoot l ≠ 0 := (cubeRoot_pos hl).ne'
    calc
      _ = ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot (n : ℝ) := by field_simp
      _ = _ := hRoot
  calc
    _ = ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot l * R := by
      change 1/C * ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot l * (C * R) = _
      field_simp
    _ = n := hBalance
    _ ≤ _ := hb

private noncomputable def smallConstant (C : ℝ) : ℝ :=
  let A := C+4
  let M : ℝ := (iterLogFactor A : ℝ) + 3
  (1 / (A^3 * M)) ^ (1/4 : ℝ)

private theorem smallConstant_pos {C : ℝ} (hC : 0 < C) : 0 < smallConstant C := by
  unfold smallConstant
  positivity

private theorem small_arithmetic {C : ℝ} (hC : 0 < C) {n j k : ℕ}
    (hj : 0 < j)
    (hk : (k : ℝ) ≤ C * cubeRoot ((j : ℝ) / (iterLogFactor (j : ℝ) : ℝ)))
    (hExchange : n ≤ 2*j+j*k) :
    smallConstant C * ((n : ℝ) ^ (3/4 : ℝ)) *
      ((iterLogFactor (n : ℝ) : ℝ) ^ (1/4 : ℝ)) ≤ (j : ℝ) := by
  let A := C + 4
  let l : ℝ := iterLogFactor (j : ℝ)
  let L : ℝ := iterLogFactor (n : ℝ)
  let M : ℝ := (iterLogFactor A : ℝ) + 3
  let u := cubeRoot ((j : ℝ)/l)
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hC]
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0:ℝ) < j := zero_lt_one.trans_le hj₁
  have hl : 1 ≤ l := by dsimp [l]; exact_mod_cast iterLogFactor_pos (j : ℝ)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hL₀ : 0 ≤ L := Nat.cast_nonneg _
  have hM : 0 < M := by dsimp [M]; positivity
  have hlupper : l ≤ 2*(j : ℝ) := by
    have hCei := iterLogFactor_le_ceil_succ (j : ℝ)
    rw [Nat.ceil_natCast] at hCei
    dsimp [l]
    exact_mod_cast (show iterLogFactor (j : ℝ) ≤ 2*j by omega)
  have hu₀ : 0 ≤ u := cubeRoot_nonneg (div_nonneg hj₀.le hl₀.le)
  have hu : (1/2 : ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hu₀
    have ht : (1/2 : ℝ) ≤ (j : ℝ)/l := (le_div_iff₀ hl₀).mpr (by linarith only [hlupper])
    rw [cubeRoot_cube (div_nonneg hj₀.le hl₀.le)]
    linarith only [ht]
  have huj : u ≤ (j : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hj₀.le
    rw [cubeRoot_cube (div_nonneg hj₀.le hl₀.le)]
    have hjl : (j : ℝ) / l ≤ (j : ℝ) := div_le_self hj₀.le hl
    have hjp : (j : ℝ) ≤ (j : ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hj₁ (by decide : 1 ≤ (3:ℕ))
    exact hjl.trans hjp
  have hN : (n : ℝ) ≤ A*(j : ℝ)*u := by
    have hE : (n : ℝ) ≤ 2*(j : ℝ)+(j : ℝ)*k := by exact_mod_cast hExchange
    have hK := mul_le_mul_of_nonneg_left hk hj₀.le
    have hU := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*(j : ℝ) by positivity)
    linarith only [hE,hK,hU,show A*(j : ℝ)*u = (j : ℝ)*(C*u) + (4*(j : ℝ))*u by dsimp [A]; ring,
      show (4*(j : ℝ))*(1/2 : ℝ) = 2*(j : ℝ) by ring]
  have hLog : L ≤ M*l := by
    have hNJ : (n : ℝ) ≤ A*(j : ℝ)^2 := by
      calc
        _ ≤ A*(j : ℝ)*u := hN
        _ ≤ (A*(j : ℝ))*(j : ℝ) := mul_le_mul_of_nonneg_left huj (by positivity)
        _ = _ := by ring
    have h := iterLogFactor_le_add_of_le_smul_sq hA hj₁ hNJ
    have h' : L ≤ l + (iterLogFactor A : ℝ) + 2 := by dsimp [L,l]; exact_mod_cast h
    have hZ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (iterLogFactor A : ℝ)+2 by positivity)
    linarith only [h',hZ,show M*l = l + ((iterLogFactor A : ℝ)+2)*l by dsimp [M]; ring,
      show ((iterLogFactor A : ℝ)+2)*1 = (iterLogFactor A : ℝ)+2 by ring]
  have hP : (n : ℝ)^3 * l ≤ A^3 * (j : ℝ)^4 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hN 3
    rw [mul_pow,mul_pow,cubeRoot_cube (div_nonneg hj₀.le hl₀.le)] at h
    have he := mul_le_mul_of_nonneg_right h hl₀.le
    have ht : A^3 * (j : ℝ)^3 * ((j : ℝ) / l) * l = A^3 * (j : ℝ)^4 := by
      field_simp
      <;> ring
    rwa [ht] at he
  have hPL : (n : ℝ)^3 * L ≤ (A^3*M) * (j : ℝ)^4 := by
    calc
      _ ≤ (n : ℝ)^3 * (M*l) := mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = M * ((n : ℝ)^3*l) := by ring
      _ ≤ M * (A^3*(j : ℝ)^4) := mul_le_mul_of_nonneg_left hP hM.le
      _ = _ := by ring
  have hDen : 0 < A^3*M := by positivity
  have hp₁ : ((n : ℝ) ^ (3/4 : ℝ))^4 = (n : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hp₂ : (L ^ (1/4 : ℝ))^4 = L := by
    rw [← Real.rpow_mul_natCast hL₀]
    norm_num
  have hp₃ : smallConstant C ^ 4 = 1/(A^3*M) := by
    change ((1/(A^3*M)) ^ (1/4 : ℝ))^4 = _
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (1/(A^3*M) : ℝ))]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hj₀.le
  rw [mul_pow,mul_pow,hp₁,hp₃]
  change 1 / (A^3*M) * (n : ℝ)^3 * (L ^ (1/4 : ℝ))^4 ≤ _
  rw [hp₂]
  rw [show 1 / (A^3*M) * (n : ℝ)^3 * L = ((n : ℝ)^3 * L)/(A^3*M) by ring]
  exact (div_le_iff₀ hDen).mpr (by simpa only [mul_comm] using hPL)

theorem iteratedLogarithmBounds_of_coveringFamily
    (hCovering : ∃ C : ℝ, 0 < C ∧ CoveringFamilyBound C) : IteratedLogarithmBounds := by
  classical
  obtain ⟨C,hC,hFam⟩ := hCovering
  refine ⟨1/C,smallConstant C,div_pos one_pos hC,smallConstant_pos hC,1,fun n hn D => ?_⟩
  refine ⟨large_from_cover hC hFam hn D,fun hSource => ?_⟩
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨Q,hQ,hMin⟩ := exists_minimum_quasiKernel D
  let j := n - Q.card
  have hj : 0 < j := by simpa only [Fintype.card_fin] using omitted_pos_of_sourceFree D hSource Q hQ
  have hFar : Fintype.card {x : Fin n // x ∉ closedOut D Q} ≤ j := by
    rw [complement_closedOut_card,Finset.card_compl,Fintype.card_fin]
    exact Nat.sub_le_sub_left (Finset.card_le_card (subset_closedOut D Q)) _
  obtain ⟨k,T,hk,hT,hCover⟩ := coveringFamily_for_fintype hFam
    (D.induce {x | x ∉ closedOut D Q}) hj hFar
  have h := minimumKernel_exchange D hSource Q hQ hMin k T hT hCover
  simp only [Fintype.card_fin] at h
  have hNum := small_arithmetic hC hj hk h
  refine ⟨Q,hQ,?_⟩
  have hQcard : Q.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ Q
  simpa only [j,Nat.cast_sub hQcard] using hNum

end QuasiKernelBounds

/- QuasiKernelBounds.CoveringFromGrowth -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

/-- The coverage estimate on eligible vertices yields a covering family by successive deletion. -/
theorem coveringFamily_of_eligibleGrowth
    (hGrow : ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], Nonempty V →
        ∀ D : Digraph V, IsOriented D →
          ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
            c * ((eligibleVertices D).card : ℝ) ^ (2/3 : ℝ) *
                cubeRoot (iterLogFactor ((eligibleVertices D).card : ℝ) : ℝ) ≤
              (((closedOut D Q) ∩ eligibleVertices D).card : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ CoveringFamilyBound C := by
  obtain ⟨c,hc,hGrow⟩ := hGrow
  refine ⟨18/c,by positivity,fun N n hN hn D => ?_⟩
  let E := orient D
  have hChoose (V : Type) [Fintype V] [DecidableEq V] (_ : Fintype.card V ≤ N)
      (hne : Nonempty V) (G : Digraph V) (hG : IsOriented G) :
      ∃ Q : Finset V, OutwardQuasiKernel G Q ∧
        coverPotential c N ((eligibleVertices G).card - ((closedOut G Q) ∩ eligibleVertices G).card) + 1 ≤
          coverPotential c N (eligibleVertices G).card := by
    letI := hne
    obtain ⟨Q,hQ,hBound⟩ := hGrow V hne G hG
    have hPos : 0 < (eligibleVertices G).card := Finset.card_pos.mpr
      ((quasiKernel_nonempty G Q hQ).mono (subset_eligibleVertices G Q hQ))
    exact ⟨Q,hQ,coverPotential_drop hc N hPos (Finset.card_le_card Finset.inter_subset_right) hBound⟩
  obtain ⟨k,Q,hk,hQ,hCover⟩ := coveringFamily_of_potential N (coverPotential c N)
    (coverPotential_nonneg hc N) (coverPotential_mono hc N) hChoose E (orient_oriented D)
    (by simpa only [Fintype.card_fin] using hn)
  have hCard : (eligibleVertices E).card ≤ N := by
    exact (Finset.card_le_univ _).trans (by simpa only [Fintype.card_fin] using hn)
  refine ⟨k,Q,hk.trans (coverPotential_bound hc hN hCard),fun i => quasiKernel_of_orient D (Q i) (hQ i),?_⟩
  intro x
  obtain ⟨i,hi⟩ := hCover x
  exact ⟨i,closeOut_orient_subset D (Q i) hi⟩

end QuasiKernelBounds

/- QuasiKernelBounds.EligibleGrowth -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

/-- The eligible-pool bound gives a quasi-kernel with large eligible coverage. -/
theorem eligibleGrowth_of_pool
    (hPool : ∃ b₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V), IsOriented D →
        ∀ (X : Finset V), (∀ x, Eligible D x → x ∈ X) →
          ∀ (b : ℕ), b₀ ≤ b →
            (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
            ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
              (X.card : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤
                (((closedOut D Q) ∩ X).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V], Nonempty V →
      ∀ D : Digraph V, IsOriented D → ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
        c * ((eligibleVertices D).card : ℝ) ^ (2 / 3 : ℝ) *
            cubeRoot (iterLogFactor ((eligibleVertices D).card : ℝ) : ℝ) ≤
          (((closedOut D Q) ∩ eligibleVertices D).card : ℝ) := by
  classical
  obtain ⟨b₀,κ,hκ,hPool⟩ := hPool
  let B : ℝ := max 1 (b₀ : ℝ)
  have hB : 1 ≤ B := le_max_left _ _
  let A : ℝ := max 1 (B / κ)
  have hA : 1 ≤ A := le_max_left _ _
  let C : ℝ := (iterLogFactor A : ℝ) + 4
  have hC : 0 < C := by positivity
  have hc : 0 < κ / (B * C) := div_pos hκ (mul_pos (zero_lt_one.trans_le hB) hC)
  refine ⟨cubeRoot (κ / (B * C)),cubeRoot_pos hc,?_⟩
  intro V _ _ hNe D hD
  letI : Nonempty V := hNe
  obtain ⟨Q,hQ,hMax⟩ := exists_max_eligible_coverage D
  let X := eligibleVertices D
  let h := X.card
  let r := ((closedOut D Q) ∩ X).card
  let b := max r b₀
  have hr : 1 ≤ r := by
    apply Finset.card_pos.mpr
    obtain ⟨x,hx⟩ := quasiKernel_nonempty D Q hQ
    exact ⟨x,Finset.mem_inter.mpr ⟨subset_closedOut D Q hx,subset_eligibleVertices D Q hQ hx⟩⟩
  have hrh : r ≤ h := Finset.card_le_card Finset.inter_subset_right
  have hh : 1 ≤ h := hr.trans hrh
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hh₁ : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hb₁ : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr.trans (le_max_left r b₀)
  have hrb : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_max_left r b₀
  have hbB : (b : ℝ) ≤ B * (r : ℝ) := by
    change (↑(max r b₀) : ℝ) ≤ _
    rw [Nat.cast_max]
    apply max_le
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg r)
    · exact (le_max_right (1 : ℝ) (b₀ : ℝ)).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ (zero_le_one.trans hB))
  have hDegree (x : V) (hx : x ∈ X) : (outNeighborsWithin D X x).card ≤ b := by
    obtain ⟨T,hT,hxT⟩ := (mem_eligibleVertices D x).mp hx
    have hsub : outNeighborsWithin D X x ⊆ closedOut D T ∩ X := by
      intro y hy
      have hy' : y ∈ X ∧ D.Arc x y := Finset.mem_filter.mp hy
      exact Finset.mem_inter.mpr ⟨(mem_closedOut _ _ _).mpr (Or.inr ⟨x,hxT,hy'.2⟩),hy'.1⟩
    exact (Finset.card_le_card hsub).trans ((hMax T hT).trans (le_max_left r b₀))
  obtain ⟨T,hT,hCover⟩ := hPool V D hD X (fun x hx => (mem_eligibleVertices D x).mpr hx)
    b (le_max_right r b₀) hDegree
  have hCoverR : (h : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤ r :=
    hCover.trans (by exact_mod_cast hMax T hT)
  have hℓr : (1 : ℝ) ≤ (iterLogFactor (r : ℝ) : ℝ) := by
    exact_mod_cast iterLogFactor_pos (r : ℝ)
  have hℓrb : (iterLogFactor (r : ℝ) : ℝ) ≤ (iterLogFactor (b : ℝ) : ℝ) := by
    exact_mod_cast iterLogFactor_mono hrb
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤
    (h : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ))) hCoverR 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ←mul_div_assoc] at hSq
  have hBase : κ * (h : ℝ)^2 * (iterLogFactor (r : ℝ) : ℝ) ≤ B * (r : ℝ)^3 := by
    calc
      _ ≤ κ * (h : ℝ)^2 * (iterLogFactor (b : ℝ) : ℝ) :=
        mul_le_mul_of_nonneg_left hℓrb (by positivity)
      _ = (h : ℝ)^2 * (κ * (iterLogFactor (b : ℝ) : ℝ)) := by ring
      _ ≤ (r : ℝ)^2 * (b : ℝ) := (div_le_iff₀ (zero_lt_one.trans_le hb₁)).mp hSq
      _ ≤ (r : ℝ)^2 * (B * (r : ℝ)) := mul_le_mul_of_nonneg_left hbB (sq_nonneg _)
      _ = _ := by ring
  have hH : (h : ℝ) ≤ A * ((r : ℝ)^2)^2 := by
    have hhSq : (h : ℝ) ≤ (h : ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hh₁ (Nat.cast_nonneg h)]
    have hHκ : (h : ℝ) * κ ≤ B * (r : ℝ)^3 := by
      have h₂ := mul_le_mul_of_nonneg_right hhSq hκ.le
      have h₃ := mul_le_mul_of_nonneg_left hℓr (show 0 ≤ κ * (h : ℝ)^2 by positivity)
      nlinarith only [hBase,h₂,h₃]
    calc
      (h : ℝ) ≤ (B * (r : ℝ)^3) / κ := (le_div_iff₀ hκ).mpr hHκ
      _ = (B / κ) * (r : ℝ)^3 := by ring
      _ ≤ A * (r : ℝ)^3 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ A * ((r : ℝ)^2)^2 := by
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
        rw [← pow_mul]
        exact pow_le_pow_right₀ hr₁ (by decide : 3 ≤ 2 * 2)
  have hℓhr := iterLogFactor_le_add_of_le_smul_sq hA (one_le_pow₀ hr₁) hH
  have hℓrr := iterLogFactor_le_succ_of_le_pow hr₁ (le_rfl : (r : ℝ)^2 ≤ (r : ℝ)^2)
  have hℓh : (iterLogFactor (h : ℝ) : ℝ) ≤ C * (iterLogFactor (r : ℝ) : ℝ) := by
    have hNat : iterLogFactor (h : ℝ) ≤ iterLogFactor (r : ℝ) + iterLogFactor A + 3 := by omega
    have hReal : (iterLogFactor (h : ℝ) : ℝ) ≤
        (iterLogFactor (r : ℝ) : ℝ) + (iterLogFactor A : ℝ) + 3 := by exact_mod_cast hNat
    have hall := mul_le_mul_of_nonneg_left hℓr
      (by positivity : 0 ≤ (iterLogFactor A : ℝ) + 3)
    unfold C
    nlinarith only [hReal,hall]
  have hProd : (κ / (B * C)) * (h : ℝ)^2 * (iterLogFactor (h : ℝ) : ℝ) ≤ (r : ℝ)^3 := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos (zero_lt_one.trans_le hB) hC)).mp
    field_simp
    have hmul := mul_le_mul_of_nonneg_left hℓh (show 0 ≤ κ * (h : ℝ)^2 by positivity)
    have hCBase := mul_le_mul_of_nonneg_right hBase hC.le
    nlinarith only [hmul,hCBase]
  refine ⟨Q,hQ,?_⟩
  change cubeRoot (κ / (B * C)) * (h : ℝ)^(2 / 3 : ℝ) *
    cubeRoot (iterLogFactor (h : ℝ) : ℝ) ≤ (r : ℝ)
  apply (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg r) (by decide : 3 ≠ 0)).mp
  rw [← cubeRoot_sq (Nat.cast_nonneg h), mul_pow, mul_pow,
    cubeRoot_cube hc.le, pow_right_comm (cubeRoot (h : ℝ)) 2 3,
    cubeRoot_cube (Nat.cast_nonneg h), cubeRoot_cube (Nat.cast_nonneg _)]
  exact hProd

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

/- QuasiKernelBounds.PoolForward -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem meanDegree_eq_two_arcs (D : Digraph V) (hD : IsOriented D) :
    meanUnderlyingDegree D = 2 * ((poolArcs D Finset.univ).card : ℝ) / Fintype.card V := by
  classical
  let A := poolArcs D Finset.univ
  let swap := Equiv.prodComm V V
  let B := A.map swap.toEmbedding
  have hB (xy : V × V) : xy ∈ B ↔ D.Arc xy.2 xy.1 := by
    simp [B, swap, A, Finset.mem_map_equiv]
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro xy hxy hxy'
    exact hD ((mem_poolArcs D Finset.univ xy).mp hxy).2 ((hB xy).mp hxy')
  have hUnion : (Finset.univ.filter fun xy : V × V => D.Adj xy.1 xy.2) = A ∪ B := by
    ext xy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Adj, Finset.mem_union,
      hB, A, mem_poolArcs]
  unfold meanUnderlyingDegree
  simp only [hUnion]
  change ((A ∪ B).card : ℝ) / Fintype.card V = _
  rw [Finset.card_union_of_disjoint hdisj]
  simp [B, A, two_mul]

omit [Fintype V] [DecidableEq V] in
theorem poolArcs_map_induce (D : Digraph V) (Y : Finset V) :
    (poolArcs (D.induce (Y : Set V)) Finset.univ).card = (poolArcs D Y).card := by
  classical
  let emb := subtypeEmbedding (· ∈ Y)
  have he : (poolArcs (D.induce (Y : Set V)) Finset.univ).map (emb.prodMap emb) =
      poolArcs D Y := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨x',y'⟩,hmem,he⟩ := Finset.mem_map.mp h
      have hx : (x'.val : V) = x := congrArg Prod.fst he
      have hy : (y'.val : V) = y := congrArg Prod.snd he
      subst x
      subst y
      exact (mem_poolArcs D Y _).mpr
        ⟨⟨x'.property,y'.property⟩, ((mem_poolArcs _ _ _).mp hmem).2⟩
    · intro h
      obtain ⟨⟨hx,hy⟩,ha⟩ := (mem_poolArcs D Y (x,y)).mp h
      exact Finset.mem_map.mpr ⟨(⟨x,hx⟩,⟨y,hy⟩), (mem_poolArcs _ _ _).mpr
        ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩,ha⟩,rfl⟩
  simpa using congrArg Finset.card he

omit [DecidableEq V] in
theorem poolArcs_card_relabel {W : Type v} [Fintype W] (e : W ≃ V) (D : Digraph V) :
    (poolArcs (relabel e D) Finset.univ).card = (poolArcs D Finset.univ).card := by
  classical
  let prodEquiv := e.prodCongr e
  have hMap : (poolArcs (relabel e D) Finset.univ).map prodEquiv.toEmbedding =
      poolArcs D Finset.univ := by
    ext xy
    obtain ⟨⟨x,y⟩,rfl⟩ := prodEquiv.surjective xy
    simp [Finset.mem_map_equiv, prodEquiv]
  simpa using congrArg Finset.card hMap

/-- The portion of the forward-set theorem used in the pool argument. -/
def PoolForwardBound (c d₀ : ℝ) : Prop :=
  ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
    0 < n → IsOriented D → ProperLabeling D label → Function.Surjective label →
    ∀ b : ℝ, d₀ ≤ b → meanUnderlyingDegree D ≤ b →
      ∃ S : Finset (Fin n), InducedAcyclic D S ∧
        c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem acyclic_subset_of_poolForward {c d₀ b : ℝ} (hf : PoolForwardBound c d₀)
    (D : Digraph V) (hD : IsOriented D) (Y : Finset V) (hY : Y.Nonempty)
    (hb₀ : d₀ ≤ b) (hb : 2 * ((poolArcs D Y).card : ℝ) / Y.card ≤ b) :
    ∃ S : Finset V, S ⊆ Y ∧ InducedAcyclic D S ∧
      c * (Y.card : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ) := by
  classical
  let n := Fintype.card Y
  let e : Fin n ≃ Y := (Fintype.equivFin Y).symm
  let E := relabel e (D.induce (Y : Set V))
  have hCard : n = Y.card := Fintype.card_coe _
  have hE : IsOriented E := (relabel_oriented_iff _ _).mpr (fun _ _ ha => hD ha)
  have hdeg : meanUnderlyingDegree E ≤ b := by
    rw [meanDegree_eq_two_arcs E hE, poolArcs_card_relabel e,
      poolArcs_map_induce, Fintype.card_fin, hCard]
    exact hb
  have hLabel : ProperLabeling E id := by
    intro x y hxy he
    change x = y at he
    rw [← he] at hxy
    exact E.loopless x hxy
  obtain ⟨S,hS,hSize⟩ := hf n n E id (hCard.symm ▸ Finset.card_pos.mpr hY) hE hLabel
    Function.surjective_id b hb₀ hdeg
  let emb := e.toEmbedding.trans (subtypeEmbedding (· ∈ Y))
  obtain ⟨rank,hRank⟩ := hS
  have hSubset : S.map emb ⊆ Y := by
    rintro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    exact (e u).property
  refine ⟨S.map emb,hSubset,⟨fun x => if hx : x ∈ Y then rank (e.symm ⟨x,hx⟩) else 0,?_⟩,?_⟩
  · intro x y hx hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    have h₁ : emb u ∈ Y := (e u).property
    have h₂ : emb v ∈ Y := (e v).property
    simp only [dif_pos h₁,dif_pos h₂]
    change rank (e.symm (e u)) < rank (e.symm (e v))
    simpa only [Equiv.symm_apply_apply] using hRank hu hv (show E.Arc u v from hxy)
  · simpa only [Finset.card_map, hCard] using hSize

end QuasiKernelBounds

/- QuasiKernelBounds.PoolInduction -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

/-- Count of vertices in the pool covered by a kernel in at most one step. -/
noncomputable def poolCoverage {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (X Q : Finset V) : ℕ :=
  ((closedOut D Q) ∩ X).card

/-- A strictly less-than-threshold pool cannot be minimal if the kernels are too large. -/
theorem poolBound_of_small_kernels {a : ℝ} (ha : 0 < a) (b : ℕ)
    (ruleOut : ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
      IsOriented D → ∀ X : Finset V,
      (∀ x, Eligible D x → x ∈ X) →
      (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
      1 < a ^ 2 * (X.card : ℝ) →
      (∀ Q, OutwardQuasiKernel D Q → (poolCoverage D X Q : ℝ) < a * X.card) →
      (∀ Q, OutwardQuasiKernel D Q → (Q.card : ℝ) < a ^ 2 * X.card) → False) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
      IsOriented D → ∀ X : Finset V,
      (∀ x, Eligible D x → x ∈ X) →
      (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
      ∃ Q, OutwardQuasiKernel D Q ∧ a * X.card ≤ (poolCoverage D X Q : ℝ) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
      IsOriented D → ∀ X : Finset V,
      X.card = n →
      (∀ x, Eligible D x → x ∈ X) →
      (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
      ∃ Q, OutwardQuasiKernel D Q ∧ a * X.card ≤ (poolCoverage D X Q : ℝ) from
    fun V _ _ D hD X hX hBound => h _ V D hD X rfl hX hBound
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ D hD X hXCard hX hBound
    by_contra! hw
    have hXne : X.Nonempty := by
      by_contra h
      have hempty : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel D
      simpa [hempty, poolCoverage] using hw Q hQ
    have hQsub (Q : Finset V) (hQ : OutwardQuasiKernel D Q) : Q ⊆ X :=
      fun x hx => hX x ⟨Q,hQ,hx⟩
    have hQne (Q : Finset V) (hQ : OutwardQuasiKernel D Q) : Q.Nonempty := by
      by_contra h
      have hempty : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      obtain ⟨x,hx⟩ := hXne
      simpa only [hempty, mem_closedOut, Finset.notMem_empty, false_or, false_and,
        exists_false] using hQ.2 x
    have hSmall (Q : Finset V) (hQ : OutwardQuasiKernel D Q) :
        (Q.card : ℝ) < a ^ 2 * X.card := by
      let P : Set V := {x | x ∉ closedOut D Q}
      let emb := subtypeEmbedding (· ∈ P)
      let X' : Finset P := X.subtype (· ∈ P)
      let D' := D.induce P
      have hD' : IsOriented D' := fun _ _ h => hD h
      have hSmaller : X'.card < n := by
        obtain ⟨q,hq⟩ := hQne Q hQ
        have hs : (X.filter (· ∈ P)) ⊂ X := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro hEq
          have hm : q ∈ X.filter (· ∈ P) := hEq.symm ▸ hQsub Q hQ hq
          exact (Finset.mem_filter.mp hm).2 (subset_closedOut _ _ hq)
        rw [← hXCard, Finset.card_subtype]
        exact Finset.card_lt_card hs
      have hIn (v : P) (hv : v ∈ X') : v.val ∈ X :=
        Finset.mem_subtype.mp hv
      have hX' : ∀ x, Eligible D' x → x ∈ X' := by
        rintro v ⟨T,hT,hv⟩
        obtain ⟨R,hR,hRT,_⟩ := liftQuasiKernel D Q hQ.1 T hT
        apply Finset.mem_subtype.mpr
        exact hX _ ⟨R,hR,hRT (Finset.mem_map.mpr ⟨v,hv,rfl⟩)⟩
      have hBound' : ∀ x ∈ X', (outNeighborsWithin D' X' x).card ≤ b := by
        intro x hx
        calc
          (outNeighborsWithin D' X' x).card =
              ((outNeighborsWithin D' X' x).map emb).card := (Finset.card_map _).symm
          _ ≤ (outNeighborsWithin D X x.val).card := by
            apply Finset.card_le_card
            intro y hy
            obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
            have hv' : v ∈ X' ∧ D'.Arc x v := by simpa [outNeighborsWithin] using hv
            exact Finset.mem_filter.mpr ⟨hIn _ hv'.1, hv'.2⟩
          _ ≤ b := hBound _ (hIn _ hx)
      obtain ⟨T,hT,hTC⟩ := ih _ hSmaller P D' hD' X' rfl hX' hBound'
      obtain ⟨R,hR,hRT,hRQ⟩ := liftQuasiKernel D Q hQ.1 T hT
      let A := ((closedOut D' T) ∩ X').map emb
      have hAR : A ⊆ closedOut D R ∩ X := by
        intro y hy
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
        have hClose := closedOut_induce_map D P T (Finset.mem_map.mpr
          ⟨v,(Finset.mem_inter.mp hv).1,rfl⟩)
        exact Finset.mem_inter.mpr ⟨closedOut_mono D hRT hClose,
          hIn _ (Finset.mem_inter.mp hv).2⟩
      have hRA : Disjoint Q A := by
        rw [Finset.disjoint_left]
        intro y hy hyA
        obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hyA
        exact v.property (subset_closedOut _ _ hy)
      have hCard : Q.card + A.card ≤ poolCoverage D X R := by
        rw [← Finset.card_union_of_disjoint hRA]
        apply Finset.card_le_card
        exact Finset.union_subset (fun y hy => Finset.mem_inter.mpr ⟨hRQ hy,hQsub Q hQ hy⟩)
          hAR
      have hACard : A.card = poolCoverage D' X' T := Finset.card_map _
      have hSplit : X'.card + poolCoverage D X Q = X.card := by
        have hMap : X'.map emb = X \ closedOut D Q := by
          ext y
          constructor
          · intro h
            obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
            exact Finset.mem_sdiff.mpr ⟨hIn _ hv, v.property⟩
          · intro h
            obtain ⟨hy, hyQ⟩ := Finset.mem_sdiff.mp h
            exact Finset.mem_map.mpr ⟨⟨y,hyQ⟩,Finset.mem_subtype.mpr hy,rfl⟩
        rw [← Finset.card_map emb, hMap, poolCoverage, Finset.inter_comm (closedOut D Q) X, Finset.card_sdiff_add_card_inter]
      have hCard' : (Q.card : ℝ) + (A.card : ℝ) ≤ (poolCoverage D X R : ℝ) := by
        exact_mod_cast hCard
      have hSplit' : (X'.card : ℝ) + (poolCoverage D X Q : ℝ) = (X.card : ℝ) := by
        exact_mod_cast hSplit
      have hFirst : (Q.card : ℝ) < a * (poolCoverage D X Q : ℝ) := by
        have hh := hw R hR
        rw [hACard] at hCard'
        nlinarith [congrArg (fun t : ℝ => a*t) hSplit']
      calc
        _ < a * (poolCoverage D X Q : ℝ) := hFirst
        _ < a ^ 2 * X.card := by
          have hh := mul_lt_mul_of_pos_left (hw Q hQ) ha
          simpa only [pow_two, mul_assoc] using hh
    obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel D
    have hQPos : (1 : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_pos.mpr (hQne Q hQ)
    exact ruleOut V D hD X hX hBound (hQPos.trans_lt (hSmall Q hQ)) hw hSmall

end QuasiKernelBounds

/- QuasiKernelBounds.PoolParameters -/
set_option autoImplicit false

namespace QuasiKernelBounds

/-- Explicit large-degree parameters for the eligible-pool sampling argument. -/
theorem pool_sampling_parameters (c d₀ : ℝ) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
      ∃ p t : ℝ,
        let a : ℝ := Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / b)
        0 < b ∧ 0 < a ∧ a ^ 2 ≤ 1 ∧ 0 < p ∧ p ≤ 1 ∧ 1 ≤ t ∧ p * t ≤ a ∧
        Real.exp 2 / (a ^ 2 * t ^ (32 : ℕ)) ≤ p / 4 ∧
        d₀ ≤ 8 * p * (b : ℝ) ∧
        ∀ x y : ℝ, 0 ≤ x → p * x / 2 ≤ y →
          32 * (a ^ 2 * x) ≤
            c * y * (iterLogFactor (8 * p * (b : ℝ)) : ℝ) / (8 * p * (b : ℝ)) := by
  let κ : ℝ := min 1 (c / 2000)
  have hκ : 0 < κ := lt_min zero_lt_one (by positivity)
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκc : κ ≤ c / 2000 := min_le_right _ _
  let M : ℝ := max 16 (max (1 / Real.sqrt κ) (max d₀ (4 * Real.exp 2 / κ)))
  have hM16 : 16 ≤ M := le_max_left _ _
  have hMκ : 1 / Real.sqrt κ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMd : d₀ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMe : 4 * Real.exp 2 / κ ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMpos : 0 < M := (by norm_num : (0 : ℝ) < 16).trans_le hM16
  obtain ⟨b₀, hb₀⟩ := exists_nat_gt (M ^ (8 : ℕ))
  refine ⟨κ,hκ,b₀,?_⟩
  intro b hb
  let B : ℝ := b
  have hB : M ^ (8 : ℕ) < B := hb₀.trans_le (show (b₀ : ℝ) ≤ (b : ℝ) from by exact_mod_cast hb)
  have hBpos : 0 < B := (pow_pos hMpos _).trans hB
  let z : ℝ := Real.rpow B (1 / 8 : ℝ)
  have hzpos : 0 < z := Real.rpow_pos_of_pos hBpos _
  have hzPow : z ^ (8 : ℕ) = B := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]
    norm_num
  have hMz : M ≤ z := by
    by_contra! h
    have hw := pow_lt_pow_left₀ h hzpos.le (show (8 : ℕ) ≠ 0 by decide)
    rw [hzPow] at hw
    linarith
  have hz16 : 16 ≤ z := hM16.trans hMz
  have hz1 : 1 ≤ z := (by norm_num : (1 : ℝ) ≤ 16).trans hz16
  let p : ℝ := 1 / z ^ (6 : ℕ)
  have hp : 0 < p := by positivity
  have hp₁ : p ≤ 1 := by
    exact (div_le_one₀ (pow_pos hzpos _)).2 (one_le_pow₀ hz1)
  have hpb : p * B = z ^ 2 := by
    rw [← hzPow]
    dsimp [p]
    field_simp
  let L : ℝ := iterLogFactor B
  have hL : 1 ≤ L := by
    change (1 : ℝ) ≤ (iterLogFactor B : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (iterLogFactor_pos B)
  have hBLog : iterLogFactor B ≤ iterLogFactor (z^2) + 2 := by
    have h1 : (1 : ℝ) ≤ (z^2)^2 := one_le_pow₀ (one_le_pow₀ hz1)
    have h2 : (1 : ℝ) ≤ z^2 := one_le_pow₀ hz1
    have hzB : B ≤ ((z^2)^2)^2 := by rw [← hzPow]; ring_nf; exact le_rfl
    have hFirst := iterLogFactor_le_succ_of_le_pow h1 hzB
    have hSecond := iterLogFactor_le_succ_of_le_pow h2 (show (z^2)^2 ≤ (z^2)^2 from le_rfl)
    omega
  have hzLog : iterLogFactor B ≤ ⌈z⌉₊ + 4 := by
    have hFirst := iterLogFactor_le_succ_of_le_pow hz1 (show z^2 ≤ z^2 from le_rfl)
    have hSecond := iterLogFactor_le_ceil_succ z
    omega
  have hLupper : L ≤ 2 * z := by
    have hLower : L ≤ (⌈z⌉₊ : ℝ) + 4 := by
      change (iterLogFactor B : ℝ) ≤ (⌈z⌉₊ : ℝ) + 4
      exact_mod_cast hzLog
    linarith [(Nat.ceil_lt_add_one hzpos.le).le]
  let a : ℝ := Real.sqrt (κ * L / B)
  have hA : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hASq : a ^ 2 = κ * L / B := Real.sq_sqrt (by positivity)
  have hASq₁ : a ^ 2 ≤ 1 := by
    rw [hASq]
    apply (div_le_one₀ hBpos).mpr
    calc
      κ * L ≤ 1 * (2 * z) := mul_le_mul hκ₁ hLupper (by positivity) zero_le_one
      _ ≤ z ^ (2 : ℕ) := by nlinarith [mul_nonneg (show 0 ≤ z - 2 by linarith) hzpos.le]
      _ ≤ z ^ (8 : ℕ) := pow_le_pow_right₀ hz1 (by decide)
      _ = B := hzPow
  have hPT : p * z ≤ a := by
    have hK : 1 ≤ Real.sqrt κ * z :=
      (div_le_iff₀ (Real.sqrt_pos.2 hκ)).mp (hMκ.trans hMz) |>.trans_eq (by ring)
    have hKsq : 1 ≤ κ * z ^ 2 := by
      calc
        (1 : ℝ) = 1 ^ (2 : ℕ) := by norm_num
        _ ≤ (Real.sqrt κ * z) ^ (2 : ℕ) := pow_le_pow_left₀ zero_le_one hK _
        _ = κ * z ^ 2 := by rw [mul_pow, Real.sq_sqrt hκ.le]
    have hKsqL : 1 ≤ κ * L * z ^ 2 :=
      hKsq.trans (mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hκ.le) (by positivity))
    apply (sq_le_sq₀ (by positivity) hA.le).mp
    rw [hASq, ← hzPow]
    apply (le_div_iff₀ (pow_pos hzpos _)).mpr
    calc
      (p*z)^2 * z ^ (8 : ℕ) = 1 / z ^ (2 : ℕ) := by
        dsimp [p]
        field_simp
      _ ≤ κ * L := (div_le_iff₀ (pow_pos hzpos _)).mpr hKsqL
  have hTail : Real.exp 2 / (a^2 * z ^ (32 : ℕ)) ≤ p / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < a^2 * z ^ (32 : ℕ))).mpr
    have hE : 4 * Real.exp 2 ≤ κ * z := by
      have h := (div_le_iff₀ hκ).mp (hMe.trans hMz)
      simpa only [mul_comm z κ] using h
    calc
      Real.exp 2 ≤ κ * z / 4 := by linarith
      _ ≤ κ * z ^ (18 : ℕ) / 4 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hz1 (by decide)) hκ.le) (by norm_num)
      _ ≤ κ * L * z ^ (18 : ℕ) / 4 := by
        have hL' := mul_le_mul_of_nonneg_left hL hκ.le
        rw [mul_one] at hL'
        gcongr
      _ = p / 4 * (a^2 * z ^ (32 : ℕ)) := by
        rw [hASq, ← hzPow]
        dsimp only [p]
        field_simp
  let deg := 8 * p * B
  have hDegEq : deg = 8 * z^2 := by
    change 8*p*B = _
    rw [mul_assoc,hpb]
  have hDegPos : 0 < deg := by positivity
  have hLogDeg : L ≤ 3 * (iterLogFactor deg : ℝ) := by
    have hdeg : z^2 ≤ deg := by rw [hDegEq]; linarith [sq_nonneg z]
    have hmono := iterLogFactor_mono hdeg
    have hdegLogPos := iterLogFactor_pos deg
    have hGoal : iterLogFactor B ≤ 3 * iterLogFactor deg := by omega
    change (iterLogFactor B : ℝ) ≤ 3 * (iterLogFactor deg : ℝ)
    exact_mod_cast hGoal
  have hBase : d₀ ≤ deg := by
    rw [hDegEq]
    have hq : d₀ ≤ z := hMd.trans hMz
    nlinarith [mul_nonneg (show 0 ≤ z - 1 by linarith) hzpos.le]
  refine ⟨p,z,by exact_mod_cast (show 0 < (b : ℝ) from hBpos),hA,hASq₁,hp,hp₁,hz1,hPT,hTail,hBase,?_⟩
  intro x y hx hy
  have hy₀ : 0 ≤ y := (by positivity : 0 ≤ p*x/2).trans hy
  change 32 * (a^2 * x) ≤ c*y* (iterLogFactor deg : ℝ) / deg
  have hCoeLe : 32 * κ ≤ c / 48 := by linarith
  calc
    _ = (32 * κ) * x * L / B := by rw [hASq]; ring
    _ ≤ (c/48) * x * L / B := by gcongr
    _ = c * (p*x/2) * (L/3) / deg := by
      dsimp [deg]
      field_simp [ne_of_gt hp,ne_of_gt hBpos]
      <;> ring
    _ ≤ c * y * (iterLogFactor deg : ℝ) / deg := by
      have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
        (by simpa only [mul_comm (3 : ℝ)] using hLogDeg)
      gcongr

end QuasiKernelBounds

/- QuasiKernelBounds.PoolTails -/
set_option autoImplicit false

namespace QuasiKernelBounds.BernoulliSample

open scoped BigOperators

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- A binomial estimate for a family of small subsets. -/
theorem card_small_family_le {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1)
    (X : Finset V) (F : Finset (Finset V)) (hF : F ⊆ X.powerset)
    (hsize : ∀ Q ∈ F, (Q.card : ℝ) ≤ u * (X.card : ℝ)) :
    (F.card : ℝ) ≤ Real.exp (u * X.card) / Real.rpow u (u * X.card) := by
  classical
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hu₀ _)).2
  calc
    _ = ∑ _Q ∈ F, Real.rpow u (u * (X.card : ℝ)) := by simp
    _ ≤ ∑ Q ∈ F, u ^ Q.card := by
      apply Finset.sum_le_sum
      intro Q hQ
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hu₀ hu₁ (hsize Q hQ)
    _ ≤ ∑ Q ∈ X.powerset, u ^ Q.card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hF
      intro Q _ _
      exact pow_nonneg hu₀.le _
    _ = (u + 1) ^ X.card := by
      simpa only [Finset.prod_const, Finset.prod_const_one, one_pow, mul_one] using
        (Finset.prod_add (fun _ : V => u) (fun _ => (1 : ℝ)) X).symm
    _ ≤ (Real.exp u) ^ X.card :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp u) _
    _ = Real.exp (u * X.card) := by rw [Real.exp_mul, Real.rpow_natCast]

/-- The union bound over all small kernels, with their coverage sets as the tests. -/
theorem prob_many_hits_le {a p t : ℝ} (ha : 0 < a) (ha₁ : a ^ 2 ≤ 1)
    (hp : 0 < p) (hp₁ : p ≤ 1) (ht : 1 ≤ t) (hpt : p * t ≤ a)
    (hTail : Real.exp 2 / (a ^ 2 * t ^ (32 : ℕ)) ≤ p / 4)
    (X : Finset V) (F : Finset (Finset V)) (hF : F ⊆ X.powerset)
    (cover : Finset V → Finset V) (hcover : ∀ Q ∈ F, ((cover Q).card : ℝ) ≤ a * X.card)
    (hsize : ∀ Q ∈ F, (Q.card : ℝ) ≤ a ^ 2 * (X.card : ℝ))
    (hs : 1 ≤ a ^ 2 * (X.card : ℝ)) :
    prob p (fun seed => ∃ Q ∈ F,
      32 * (a ^ 2 * (X.card : ℝ)) ≤ ((sample (cover Q) seed).card : ℝ)) ≤ p / 4 := by
  classical
  let u := a ^ 2
  let s := u * (X.card : ℝ)
  have hu : 0 < u := by positivity
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hDen : 0 < Real.rpow t (32 * s) := Real.rpow_pos_of_pos ht₀ _
  have hCount : (F.card : ℝ) ≤ Real.exp s / Real.rpow u s :=
    card_small_family_le hu ha₁ X F hF hsize
  have hHit (Q : Finset V) (hQ : Q ∈ F) :
      (1 - p + p * t) ^ (cover Q).card ≤ Real.exp s := by
    have hpt₀ : 0 ≤ p * t := by positivity
    calc
      _ ≤ (Real.exp (p * t)) ^ (cover Q).card := by
        apply pow_le_pow_left₀ (by linarith)
        linarith [Real.add_one_le_exp (p * t)]
      _ = Real.exp ((p * t) * (cover Q).card) := by
        rw [Real.exp_mul (p * t) ((cover Q).card : ℝ), Real.rpow_natCast]
      _ ≤ Real.exp s := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ a * (cover Q).card := mul_le_mul_of_nonneg_right hpt (Nat.cast_nonneg _)
          _ ≤ a * (a * X.card) := mul_le_mul_of_nonneg_left (hcover Q hQ) ha.le
          _ = _ := by simp [s,u,pow_two,mul_assoc]
  let BadFor (Q : Finset V) (seed : V → Bool) : Prop :=
    32 * s ≤ ((sample (cover Q) seed).card : ℝ)
  change prob p (fun seed => ∃ Q ∈ F, BadFor Q seed) ≤ p / 4
  calc
    _ ≤ ∑ Q ∈ F, prob p (BadFor Q) := prob_exists_mem_le hp.le hp₁ F BadFor
    _ ≤ ∑ _Q ∈ F, Real.exp s / Real.rpow t (32*s) := by
      apply Finset.sum_le_sum
      intro Q hQ
      exact (prob_large_intersection_le hp.le hp₁ ht (cover Q)).trans
        (div_le_div_of_nonneg_right (hHit Q hQ) hDen.le)
    _ = (F.card : ℝ) * (Real.exp s / Real.rpow t (32*s)) := by simp
    _ ≤ (Real.exp s / Real.rpow u s) * (Real.exp s / Real.rpow t (32*s)) := by
      exact mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = Real.rpow (Real.exp 2 / (u * t ^ (32 : ℕ))) s := by
      change Real.exp s / (u ^ s) * (Real.exp s / t ^ (32*s)) =
        (Real.exp 2 / (u * t ^ (32 : ℕ))) ^ s
      rw [Real.div_rpow (Real.exp_nonneg 2) (by positivity : 0 ≤ u * t ^ (32 : ℕ)),
        Real.mul_rpow hu.le (by positivity : 0 ≤ t ^ (32 : ℕ)),
        ← Real.rpow_natCast t (32 : ℕ), ← Real.rpow_mul ht₀.le,
        ← Real.exp_mul, show (2 : ℝ) * s = s + s by ring, Real.exp_add]
      norm_num
      ring
    _ ≤ Real.rpow (p / 4) s := Real.rpow_le_rpow (by positivity) hTail (by linarith)
    _ ≤ p / 4 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < p / 4) (by linarith) hs

end QuasiKernelBounds.BernoulliSample

/- QuasiKernelBounds.Pool -/
set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission BernoulliSample

universe u

/-- The eligible-pool bound, obtained from the forward-set estimate. -/
theorem eligiblePoolGeneral_of_forward {c d₀ : ℝ} (hc : 0 < c) (hf : PoolForwardBound c d₀) :
    ∃ b₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V), IsOriented D →
        ∀ (X : Finset V), (∀ x, Eligible D x → x ∈ X) →
          ∀ (b : ℕ), b₀ ≤ b →
            (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
            ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
              (X.card : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤
                (((closedOut D Q) ∩ X).card : ℝ) := by
  classical
  obtain ⟨κ,hκ,b₀,hParams⟩ := pool_sampling_parameters c d₀ hc
  refine ⟨b₀,κ,hκ,?_⟩
  intro V _ _ D hD X hX b hB hNeigh
  let a : ℝ := Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ))
  obtain ⟨p,t,hb,ha,ha₁,hp,hp₁,ht,hpt,hTail,hDeg,hEstimate⟩ := hParams b hB
  have h : ∃ Q, OutwardQuasiKernel D Q ∧
      a * (X.card : ℝ) ≤ (poolCoverage D X Q : ℝ) := by
    apply poolBound_of_small_kernels ha b ?_ V D hD X hX hNeigh
    intro W _ _ E hE Z hZ hBound hSize hCoverSmall hKernelsSmall
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    let F := Z.powerset.filter (OutwardQuasiKernel E)
    let coverage (Q : Finset W) := (closedOut E Q) ∩ Z
    let Bad (seed : W → Bool) : Prop := ∃ Q ∈ F,
      32 * (a ^ 2 * (Z.card : ℝ)) ≤ ((sample (coverage Q) seed).card : ℝ)
    have hF : F ⊆ Z.powerset := Finset.filter_subset _ _
    have hFQ (Q : Finset W) (hQ : OutwardQuasiKernel E Q) : Q ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (fun v hv => hZ _ ⟨Q,hQ,hv⟩),hQ⟩
    have hBad : prob p Bad ≤ p / 4 :=
      prob_many_hits_le ha ha₁ hp hp₁ ht hpt hTail Z F hF coverage
        (fun Q hQ => (hCoverSmall Q (Finset.mem_filter.mp hQ).2).le)
        (fun Q hQ => (hKernelsSmall Q (Finset.mem_filter.mp hQ).2).le) hSize.le
    have hZpos : Z.Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      norm_num [he] at hSize
    obtain ⟨seed,hClear,hSamples,hArcs⟩ := choose_sparse_sample hp hp₁ hb' E Z hZpos
      (by exact_mod_cast poolArcs_card_le E Z b hBound) Bad hBad
    let Y := sample Z seed
    have hZreal : 0 < (Z.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hZpos
    have hYreal : 0 < (Y.card : ℝ) := (by positivity : 0 < p * Z.card / 2).trans_le hSamples
    have hYpos : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYreal)
    have hMean : 2 * ((poolArcs E Y).card : ℝ) / Y.card ≤ 8 * p * (b : ℝ) := by
      apply (div_le_iff₀ hYreal).mpr
      calc
        _ ≤ 2 * (4 * p * b * Y.card) := mul_le_mul_of_nonneg_left hArcs (by norm_num)
        _ = _ := by ring
    obtain ⟨S,hSY,hSA,hSSize⟩ := acyclic_subset_of_poolForward hf E hE Y hYpos hDeg hMean
    obtain ⟨Q,hQ,hQS⟩ := acyclic_covered E S hSA
    apply hClear
    refine ⟨Q,hFQ Q hQ,?_⟩
    have hSub : S ⊆ sample (coverage Q) seed := by
      intro x hx
      obtain ⟨hz,hs⟩ := (mem_sample Z seed x).mp (hSY hx)
      exact (mem_sample _ _ _).mpr ⟨Finset.mem_inter.mpr ⟨hQS hx,hz⟩,hs⟩
    have hCardSub : (S.card : ℝ) ≤ (sample (coverage Q) seed).card := by
      exact_mod_cast Finset.card_le_card hSub
    exact ((hEstimate (Z.card : ℝ) (Y.card : ℝ) (by positivity) hSamples).trans
      hSSize).trans hCardSub
  simpa only [a,poolCoverage,mul_comm] using h

/-- Lemma 2.1 reduced to the forward-set estimate. -/
theorem eligiblePool_of_forward {c d₀ : ℝ} (hc : 0 < c) (hf : PoolForwardBound c d₀) :
    ∃ b₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (n : ℕ) (D : Digraph (Fin n)), IsOriented D →
        ∀ (X : Finset (Fin n)), (∀ x, Eligible D x → x ∈ X) →
          ∀ (b : ℕ), b₀ ≤ b →
            (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
            ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
              (X.card : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤
                (((closedOut D Q) ∩ X).card : ℝ) := by
  obtain ⟨b₀,κ,hκ,h⟩ := eligiblePoolGeneral_of_forward.{0} hc hf
  exact ⟨b₀,κ,hκ,fun n => h (Fin n)⟩

end QuasiKernelBounds

open QuasiKernelBounds BorelGraphMission

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 1 ≤ N → n ≤ N → ∀ D : Digraph (Fin n),
      ∃ (k : ℕ) (Q : Fin k → Finset (Fin n)),
        (k : ℝ) ≤ C * Real.rpow ((N : ℝ) / (iterLogFactor (N : ℝ) : ℝ)) (1 / 3 : ℝ) ∧
        (∀ i, OutwardQuasiKernel D (Q i)) ∧
        ∀ x : Fin n, ∃ i, x ∈ closedOut D (Q i) := by
  obtain ⟨c, d₀, hc, _, hForward⟩ := QuasiKernelBounds.forwardSetMean
  have hAcyclic : QuasiKernelBounds.PoolForwardBound c d₀ := by
    unfold QuasiKernelBounds.PoolForwardBound
    intro n k D label hn hD hLabel hSurj b hb₀ hb
    exact (hForward n k D label hn hD hLabel hSurj b hb₀ hb).2
  exact coveringFamily_of_eligibleGrowth
    (eligibleGrowth_of_pool (eligiblePoolGeneral_of_forward hc hAcyclic))

#print axioms solution
