-- Prove2me | Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
-- name    : RectangleTilingsEventClustering
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:34.994903+00:00
-- url     : https://prove2.me/theorems/3b07a58f-a043-5f3d-b152-92aa8236668f
-- title:
--   RectangleTilingsEventClustering

import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-!
# Bounded envelopes for finite event clusters

An event may be a physical interval or a single literal endpoint. Form
the hull of each cluster of original events, add the work and endpoint
padding, and round both ends outward to the phase grid.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

@[ext] structure EventInterval where
  lower : ℤ
  upper : ℤ
  ordered : lower ≤ upper

namespace EventInterval

def point (height : ℤ) : EventInterval := ⟨height, height, le_rfl⟩

def width (A : EventInterval) : ℕ := (A.upper - A.lower).toNat

@[simp] theorem width_cast (A : EventInterval) : (A.width : ℤ) = A.upper - A.lower :=
  Int.toNat_of_nonneg (sub_nonneg.mpr A.ordered)

@[simp] theorem width_point (height : ℤ) : (point height).width = 0 := by simp [point, width]

def IsInside (A B : EventInterval) : Prop := B.lower ≤ A.lower ∧ A.upper ≤ B.upper

theorem IsInside.trans {A B C : EventInterval} (hAB : A.IsInside B) (hBC : B.IsInside C) :
    A.IsInside C := ⟨hBC.1.trans hAB.1, hAB.2.trans hBC.2⟩

theorem IsInside.width_le {A B : EventInterval} (h : A.IsInside B) : A.width ≤ B.width := by
  apply Int.ofNat_le.mp
  simp only [width_cast]
  obtain ⟨hl, hu⟩ := h
  omega

/-- One member buffered from the ambient endpoints by the full interval
budget suffices to keep its entire container inside the ambient interval. -/
theorem IsInside.container_inside_of_ambient_buffer {A E ambient : EventInterval}
    (hAE : A.IsInside E) (budget : ℕ) (hw : E.width ≤ budget)
    (hbuffer : ambient.lower + (budget : ℤ) ≤ A.lower ∧ A.upper + (budget : ℤ) ≤ ambient.upper) :
    E.IsInside ambient := by
  have hw' : E.upper - E.lower ≤ (budget : ℤ) := by
    rw [← E.width_cast]
    exact_mod_cast hw
  have ha := A.ordered
  obtain ⟨hlo, hhi⟩ := hAE
  exact ⟨by omega, by omega⟩

def hull (A B : EventInterval) : EventInterval :=
  ⟨min A.lower B.lower, max A.upper B.upper,
    (min_le_left _ _).trans (A.ordered.trans (le_max_left _ _))⟩

theorem hull_inside_hull {A B C D : EventInterval} (hAC : A.IsInside C) (hBD : B.IsInside D) :
    (A.hull B).IsInside (C.hull D) :=
  ⟨min_le_min hAC.1 hBD.1, max_le_max hAC.2 hBD.2⟩

/-- Closed envelopes meet, including a shared endpoint. -/
def Meet (A B : EventInterval) : Prop := A.lower ≤ B.upper ∧ B.lower ≤ A.upper

/-- The work bands have a strictly positive gap in one of the two orders. -/
def Separated (A B : EventInterval) : Prop := A.upper < B.lower ∨ B.upper < A.lower

theorem separated_iff_not_meet (A B : EventInterval) : A.Separated B ↔ ¬ A.Meet B := by
  unfold Separated Meet
  omega

theorem hull_width_le_add_of_meet {A B : EventInterval} (h : A.Meet B) :
    (A.hull B).width ≤ A.width + B.width := by
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add, width_cast, hull]
  obtain ⟨hl, hu⟩ := h
  have ha := A.ordered
  have hb := B.ordered
  omega



end EventInterval

/-- Actual physical hull of a nonempty cluster. The empty value is only
used to make the function total. -/
def eventPhysicalHull {ι : Type*} (source : ι → EventInterval) (C : Finset ι) : EventInterval :=
  if h : C.Nonempty then
    ⟨C.inf' h (fun i => (source i).lower), C.sup' h (fun i => (source i).upper), by
      obtain ⟨i, hi⟩ := h
      exact (Finset.inf'_le (fun i => (source i).lower) hi).trans
        ((source i).ordered.trans (Finset.le_sup' (fun i => (source i).upper) hi))⟩
  else ⟨0, 0, le_rfl⟩

theorem inside_eventPhysicalHull {ι : Type*} (source : ι → EventInterval) {C : Finset ι}
    {i : ι} (hi : i ∈ C) : (source i).IsInside (eventPhysicalHull source C) := by
  have hC : C.Nonempty := ⟨i, hi⟩
  unfold eventPhysicalHull
  rw [dif_pos hC]
  exact ⟨Finset.inf'_le (fun i => (source i).lower) hi,
    Finset.le_sup' (fun i => (source i).upper) hi⟩

@[simp] theorem eventPhysicalHull_singleton {ι : Type*} (source : ι → EventInterval) (i : ι) :
    eventPhysicalHull source {i} = source i := by
  apply EventInterval.ext <;> simp [eventPhysicalHull]

theorem eventPhysicalHull_union {ι : Type*} [DecidableEq ι] (source : ι → EventInterval)
    {A B : Finset ι} (hA : A.Nonempty) (hB : B.Nonempty) :
    eventPhysicalHull source (A ∪ B) = (eventPhysicalHull source A).hull (eventPhysicalHull source B) := by
  have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  apply EventInterval.ext
  · simp [eventPhysicalHull, EventInterval.hull, hAB, hA, hB, Finset.inf'_union]
  · simp [eventPhysicalHull, EventInterval.hull, hAB, hA, hB, Finset.sup'_union]

/-- Work added on the upper side and a buffer on both sides, with the two
endpoints rounded outward independently to multiples of the period. -/
def eventWorkEnvelope (M padding : ℕ) (W : ℕ → ℕ) (hM : 0 < M) (A : EventInterval) :
    EventInterval :=
  ⟨-roundUpMultiple M ((padding : ℤ) - A.lower),
    roundUpMultiple M (A.upper + (W A.width : ℤ) + (padding : ℤ)), by
      have hl := (roundUpMultiple_spec hM ((padding : ℤ) - A.lower)).2.1
      have hu := (roundUpMultiple_spec hM (A.upper + (W A.width : ℤ) + (padding : ℤ))).2.1
      have ha := A.ordered
      omega⟩

theorem eventWorkEnvelope_pad (M padding : ℕ) (W : ℕ → ℕ) (hM : 0 < M) (A : EventInterval) :
    let E := eventWorkEnvelope M padding W hM A
    E.lower + (padding : ℤ) ≤ A.lower ∧ A.upper + (W A.width : ℤ) + (padding : ℤ) ≤ E.upper := by
  have hl := (roundUpMultiple_spec hM ((padding : ℤ) - A.lower)).2.1
  refine ⟨?_, (roundUpMultiple_spec hM _).2.1⟩
  change -roundUpMultiple M ((padding : ℤ) - A.lower) + (padding : ℤ) ≤ A.lower
  omega

theorem inside_eventWorkEnvelope (M padding : ℕ) (W : ℕ → ℕ) (hM : 0 < M) (A : EventInterval) :
    A.IsInside (eventWorkEnvelope M padding W hM A) := by
  obtain ⟨hl, hu⟩ := eventWorkEnvelope_pad M padding W hM A
  exact ⟨by omega, by omega⟩

theorem eventWorkEnvelope_dvd (M padding : ℕ) (W : ℕ → ℕ) (hM : 0 < M) (A : EventInterval) :
    let E := eventWorkEnvelope M padding W hM A
    (M : ℤ) ∣ E.lower ∧ (M : ℤ) ∣ E.upper :=
  ⟨dvd_neg.mpr (roundUpMultiple_spec hM _).1, (roundUpMultiple_spec hM _).1⟩

/-- The original event endpoints retain their literal locations, with
the required margin on both ends of their containing work band. -/
theorem eventWorkEnvelope_member_padding {ι : Type*} (source : ι → EventInterval)
    {C : Finset ι} {i : ι} (hi : i ∈ C) (M padding : ℕ) (W : ℕ → ℕ) (hM : 0 < M) :
    let E := eventWorkEnvelope M padding W hM (eventPhysicalHull source C)
    E.lower + (padding : ℤ) ≤ (source i).lower ∧
      (source i).upper + (padding : ℤ) ≤ E.upper := by
  obtain ⟨hl, hu⟩ := inside_eventPhysicalHull source hi
  obtain ⟨hEl, hEu⟩ := eventWorkEnvelope_pad M padding W hM (eventPhysicalHull source C)
  exact ⟨hEl.trans hl, by omega⟩



theorem eventWorkEnvelope_width_le (M padding : ℕ) (W : ℕ → ℕ) (hM : 0 < M) (A : EventInterval) :
    (eventWorkEnvelope M padding W hM A).width ≤ A.width + W A.width + 2 * padding + 2 * M := by
  have hl := (roundUpMultiple_spec hM ((padding : ℤ) - A.lower)).2.2
  have hu := (roundUpMultiple_spec hM (A.upper + (W A.width : ℤ) + (padding : ℤ))).2.2
  have hw := A.width_cast
  apply Int.ofNat_le.mp
  simp only [EventInterval.width_cast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, eventWorkEnvelope]
  omega

/-- If the work envelopes meet, the recomputed physical hull is bounded
by the sum of the old envelope widths. This also covers touching bands. -/
theorem eventHull_width_le_of_workEnvelope_meet (M padding : ℕ) (W : ℕ → ℕ)
    (hM : 0 < M) (A B : EventInterval)
    (h : (eventWorkEnvelope M padding W hM A).Meet (eventWorkEnvelope M padding W hM B)) :
    (A.hull B).width ≤
      A.width + W A.width + B.width + W B.width + 4 * padding + 4 * M := by
  have hin := EventInterval.hull_inside_hull
    (inside_eventWorkEnvelope M padding W hM A) (inside_eventWorkEnvelope M padding W hM B)
  have hsum := hin.width_le.trans (EventInterval.hull_width_le_add_of_meet h)
  have hA := eventWorkEnvelope_width_le M padding W hM A
  have hB := eventWorkEnvelope_width_le M padding W hM B
  omega

/-- Iterating the merge budget bounds physical hulls by cluster size. -/
def eventClusterHullBound (D padding M : ℕ) (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => D
  | n + 1 =>
    let b := eventClusterHullBound D padding M W n
    2 * b + 2 * W b + 4 * padding + 4 * M

theorem eventClusterHullBound_mono (D padding M : ℕ) (W : ℕ → ℕ) :
    Monotone (eventClusterHullBound D padding M W) := by
  apply monotone_nat_of_le_succ
  intro n
  change eventClusterHullBound D padding M W n ≤
    2 * eventClusterHullBound D padding M W n + 2 * W (eventClusterHullBound D padding M W n) +
      4 * padding + 4 * M
  omega

/-- Uniform budget for the final rounded envelope of a cluster. -/
def eventClusterWorkBound (D padding M : ℕ) (W : ℕ → ℕ) (n : ℕ) : ℕ :=
  let b := eventClusterHullBound D padding M W n
  b + W b + 2 * padding + 2 * M

structure IsEventPartition {ι : Type*} [DecidableEq ι]
    (events : Finset ι) (clusters : Finset (Finset ι)) : Prop where
  nonempty : ∀ C ∈ clusters, C.Nonempty
  disjoint : (clusters : Set (Finset ι)).PairwiseDisjoint (fun C => C)
  cover : clusters.biUnion (fun C => C) = events

theorem IsEventPartition.members_subset {ι : Type*} [DecidableEq ι]
    {events : Finset ι} {clusters : Finset (Finset ι)} (h : IsEventPartition events clusters)
    {C : Finset ι} (hC : C ∈ clusters) : C ⊆ events := by
  intro i hi
  rw [← h.cover]
  exact Finset.mem_biUnion.mpr ⟨C, hC, hi⟩

private theorem singleton_eventPartition {ι : Type*} [DecidableEq ι] (events : Finset ι) :
    IsEventPartition events (events.image (fun i => ({i} : Finset ι))) := by
  constructor
  · intro C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.singleton_nonempty i
  · intro C hC D hD hCD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
    apply Finset.disjoint_left.mpr
    intro k hk hl
    have hki : k = i := Finset.mem_singleton.mp hk
    have hkj : k = j := Finset.mem_singleton.mp hl
    exact hCD (congrArg (fun i' : ι => ({i'} : Finset ι)) (hki.symm.trans hkj))
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨C, ⟨j, hj, rfl⟩, hi⟩
      exact (Finset.mem_singleton.mp hi).symm ▸ hj
    · intro hi
      exact ⟨{i}, ⟨i, hi, rfl⟩, Finset.mem_singleton_self i⟩

def mergeEventClusters {ι : Type*} [DecidableEq ι] (clusters : Finset (Finset ι))
    (A B : Finset ι) : Finset (Finset ι) :=
  insert (A ∪ B) ((clusters.erase A).erase B)

/-- Merge two distinct clusters, preserving the literal partition and
strictly decreasing its number of members. -/
theorem IsEventPartition.merge {ι : Type*} [DecidableEq ι]
    {events : Finset ι} {clusters : Finset (Finset ι)} (h : IsEventPartition events clusters)
    {A B : Finset ι} (hA : A ∈ clusters) (hB : B ∈ clusters) (hne : A ≠ B) :
    IsEventPartition events (mergeEventClusters clusters A B) ∧
      (mergeEventClusters clusters A B).card < clusters.card := by
  let rest := (clusters.erase A).erase B
  let merged := A ∪ B
  have hrest (C : Finset ι) (hC : C ∈ rest) : C ∈ clusters ∧ C ≠ A ∧ C ≠ B := by
    obtain ⟨hcB, hc⟩ := Finset.mem_erase.mp hC
    obtain ⟨hcA, hc⟩ := Finset.mem_erase.mp hc
    exact ⟨hc, hcA, hcB⟩
  have hdisj (C : Finset ι) (hC : C ∈ rest) : Disjoint merged C := by
    obtain ⟨hC', hcA, hcB⟩ := hrest C hC
    apply Finset.disjoint_left.mpr
    intro i hi hc
    rcases Finset.mem_union.mp hi with ha | hb
    · exact Finset.disjoint_left.mp (h.disjoint hA hC' hcA.symm) ha hc
    · exact Finset.disjoint_left.mp (h.disjoint hB hC' hcB.symm) hb hc
  have hmerged : merged.Nonempty := (h.nonempty A hA).mono Finset.subset_union_left
  have hnot : merged ∉ rest := by
    intro hm
    obtain ⟨i, hi⟩ := hmerged
    exact Finset.disjoint_left.mp (hdisj merged hm) hi hi
  change IsEventPartition events (insert merged rest) ∧ (insert merged rest).card < clusters.card
  constructor
  · constructor
    · intro C hc
      rcases Finset.mem_insert.mp hc with he | hc'
      · exact he.symm ▸ hmerged
      · exact h.nonempty C (hrest C hc').1
    · intro C hc D hd hCD
      rcases Finset.mem_insert.mp hc with he | hc'
      · subst C
        exact hdisj D ((Finset.mem_insert.mp hd).resolve_left hCD.symm)
      · rcases Finset.mem_insert.mp hd with he | hd'
        · subst D
          exact (hdisj C hc').symm
        · exact h.disjoint (hrest C hc').1 (hrest D hd').1 hCD
    · ext i
      constructor
      · intro hi
        obtain ⟨C, hc, hi⟩ := Finset.mem_biUnion.mp hi
        rcases Finset.mem_insert.mp hc with he | hc'
        · subst C
          rcases Finset.mem_union.mp hi with hai | hbi
          · exact h.members_subset hA hai
          · exact h.members_subset hB hbi
        · exact h.members_subset (hrest C hc').1 hi
      · intro hi
        obtain ⟨C, hc, hi⟩ := Finset.mem_biUnion.mp (h.cover.symm ▸ hi)
        by_cases hcA : C = A
        · exact Finset.mem_biUnion.mpr ⟨merged, Finset.mem_insert_self _ _,
            Finset.mem_union_left B (hcA ▸ hi)⟩
        by_cases hcB : C = B
        · exact Finset.mem_biUnion.mpr ⟨merged, Finset.mem_insert_self _ _,
            Finset.mem_union_right A (hcB ▸ hi)⟩
        · exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hcB, Finset.mem_erase.mpr ⟨hcA, hc⟩⟩), hi⟩
  · have hcard₁ := Finset.card_erase_add_one hA
    have hb : B ∈ clusters.erase A := Finset.mem_erase.mpr ⟨hne.symm, hB⟩
    have hcard₂ : rest.card + 1 = (clusters.erase A).card := Finset.card_erase_add_one hb
    rw [Finset.card_insert_of_notMem hnot, hcard₂]
    omega

/-- A finite family of arbitrary possibly overlapping event intervals
admits a partition into bounded, pairwise separated, phase-rounded work
bands. Each band is recomputed from the exact hull of its original events.
No bound on the absolute locations of the events enters the conclusion. -/
theorem exists_separated_eventWorkEnvelopes {ι : Type*} [DecidableEq ι]
    (events : Finset ι) (source : ι → EventInterval) (initial padding M : ℕ)
    (W : ℕ → ℕ) (hW : Monotone W) (hM : 0 < M)
    (hinitial : ∀ i ∈ events, (source i).width ≤ initial) :
    ∃ clusters : Finset (Finset ι), IsEventPartition events clusters ∧
      clusters.card ≤ events.card ∧
      (∀ C ∈ clusters, (eventPhysicalHull source C).width ≤
        eventClusterHullBound initial padding M W C.card) ∧
      (∀ C ∈ clusters,
        (eventWorkEnvelope M padding W hM (eventPhysicalHull source C)).width ≤
          eventClusterWorkBound initial padding M W events.card) ∧
      ∀ A ∈ clusters, ∀ B ∈ clusters, A ≠ B →
        (eventWorkEnvelope M padding W hM (eventPhysicalHull source A)).Separated
          (eventWorkEnvelope M padding W hM (eventPhysicalHull source B)) := by
  classical
  let bound := eventClusterHullBound initial padding M W
  let env (C : Finset ι) := eventWorkEnvelope M padding W hM (eventPhysicalHull source C)
  let admissible (Q : Finset (Finset ι)) : Prop :=
    IsEventPartition events Q ∧ ∀ C ∈ Q, (eventPhysicalHull source C).width ≤ bound C.card
  have hmono : Monotone bound := eventClusterHullBound_mono initial padding M W
  let single := events.image (fun i => ({i} : Finset ι))
  have hsingle : admissible single := by
    refine ⟨singleton_eventPartition events, ?_⟩
    intro C hC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
    rw [eventPhysicalHull_singleton, Finset.card_singleton]
    exact (hinitial i hi).trans (hmono (Nat.zero_le 1))
  have hex : ∃ n : ℕ, ∃ Q : Finset (Finset ι), admissible Q ∧ Q.card = n :=
    ⟨single.card, single, hsingle, rfl⟩
  obtain ⟨Q, ⟨hQ, hwidth⟩, hcard⟩ := Nat.find_spec hex
  have hminimal (R : Finset (Finset ι)) (hR : admissible R) : Q.card ≤ R.card :=
    hcard.trans_le (Nat.find_min' hex ⟨R, hR, rfl⟩)
  refine ⟨Q, hQ, (hminimal single hsingle).trans Finset.card_image_le, hwidth, ?_, ?_⟩
  · intro C hC
    have hc : (eventPhysicalHull source C).width ≤ bound events.card :=
      (hwidth C hC).trans (hmono (Finset.card_le_card (hQ.members_subset hC)))
    have hWork := hW hc
    refine (eventWorkEnvelope_width_le M padding W hM (eventPhysicalHull source C)).trans ?_
    change (eventPhysicalHull source C).width + W (eventPhysicalHull source C).width +
        2 * padding + 2 * M ≤ bound events.card + W (bound events.card) + 2 * padding + 2 * M
    omega
  · intro A hA B hB hAB
    apply (EventInterval.separated_iff_not_meet (env A) (env B)).mpr
    intro hmeet
    obtain ⟨hPart, hsmaller⟩ := hQ.merge hA hB hAB
    let next := mergeEventClusters Q A B
    have hmergeWidth : (eventPhysicalHull source (A ∪ B)).width ≤ bound (A ∪ B).card := by
      let n := max A.card B.card
      have ha : (eventPhysicalHull source A).width ≤ bound n :=
        (hwidth A hA).trans (hmono (le_max_left _ _))
      have hb : (eventPhysicalHull source B).width ≤ bound n :=
        (hwidth B hB).trans (hmono (le_max_right _ _))
      have hphysical := eventHull_width_le_of_workEnvelope_meet M padding W hM
        (eventPhysicalHull source A) (eventPhysicalHull source B) hmeet
      rw [← eventPhysicalHull_union source (hQ.nonempty A hA) (hQ.nonempty B hB)] at hphysical
      have hstep : (eventPhysicalHull source (A ∪ B)).width ≤ bound (n + 1) := by
        have hWa := hW ha
        have hWb := hW hb
        change (eventPhysicalHull source (A ∪ B)).width ≤
          2 * bound n + 2 * W (bound n) + 4 * padding + 4 * M
        omega
      have hn : n + 1 ≤ (A ∪ B).card := by
        have ha' := Finset.card_pos.mpr (hQ.nonempty A hA)
        have hb' := Finset.card_pos.mpr (hQ.nonempty B hB)
        rw [Finset.card_union_of_disjoint (hQ.disjoint hA hB hAB)]
        dsimp only [n]
        omega
      exact hstep.trans (hmono hn)
    have hNext : admissible next := by
      refine ⟨hPart, ?_⟩
      intro C hC
      change C ∈ insert (A ∪ B) ((Q.erase A).erase B) at hC
      rcases Finset.mem_insert.mp hC with hEq | hRest
      · subst C
        exact hmergeWidth
      · exact hwidth C (Finset.mem_erase.mp (Finset.mem_erase.mp hRest).2).2
    exact (not_le_of_gt hsmaller) (hminimal next hNext)

end ContinuousRectangleTilings


