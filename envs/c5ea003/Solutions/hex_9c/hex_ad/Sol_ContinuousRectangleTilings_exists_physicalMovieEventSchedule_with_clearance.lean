-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_physicalMovieEventSchedule_with_clearance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:45:50.858482+00:00
-- url     : https://prove2.me/submissions/04eafbe2-0112-41d9-ba3f-f512b144ad6d

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Theorems.hex_4a.hex_76.Thm_ContinuousRectangleTilings_exists_clipped_movieEventSchedule_with_clearance

/-! Allocate literal physical endpoints and whole base runs to periodic bands. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings







/-- A base run receives one band for its entire movie support. When it
touches an outer face, that band runs up to the fixed cap cut. Other
holes contribute their interior endpoints individually. -/
theorem exists_physicalMovieEventSchedule_with_clearance_p2mProof_7e2fc45fad0d {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (isRun : ι → Bool) (A : ι → EventInterval)
    (outerStart outerFinish start finish : ℤ) (M bound padding collar : ℕ) (hM : 0 < M) (hCollar : M ∣ collar)
    (work : ℕ → ℕ) (hWork : Monotone work)
    (hPhase : finish ≡ start [ZMOD (M : ℤ)])
    (hCuts : outerStart ≤ start ∧ start + 2 * (padding : ℤ) ≤ finish ∧ finish ≤ outerFinish)
    (hPhysical : ∀ p ∈ I, outerStart ≤ (A p).lower ∧ (A p).upper ≤ outerFinish)
    (hGap : ∀ p ∈ I,
      ((A p).lower = outerStart ∨ start + (padding : ℤ) ≤ (A p).lower) ∧
      ((A p).upper = outerFinish ∨ (A p).upper + (padding : ℤ) ≤ finish))
    (hReach : ∀ p ∈ I, start + (padding : ℤ) ≤ (A p).upper ∧
      (A p).lower + (padding : ℤ) ≤ finish)
    (hRod : ∀ p ∈ I, isRun p = true → (A p).width ≤ bound) :
    ∃ (events : Finset (PhysicalMovieEvent ι)) (clusters : Finset (Finset (PhysicalMovieEvent ι)))
      (ordered : List (Finset (PhysicalMovieEvent ι))) (band : Finset (PhysicalMovieEvent ι) → EventInterval),
      IsEventPartition events clusters ∧ events.card ≤ 3 * I.card ∧ clusters.card ≤ events.card ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun C D => (band C).upper + 2 * (collar : ℤ) < (band D).lower) ∧
      (∀ C ∈ clusters, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound bound (padding + collar) M work events.card ∧
        2 * padding ≤ (band C).width) ∧
      (∀ p ∈ I, isRun p = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
        (if (A p).lower = outerStart then (band C).lower = start
          else (band C).lower + (padding : ℤ) ≤ (A p).lower) ∧
        (if (A p).upper = outerFinish then (band C).upper = finish
          else (A p).upper + (padding : ℤ) ≤ (band C).upper)) ∧
      (∀ p ∈ I, isRun p = false →
        ((A p).lower ≠ outerStart → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).lower ∧ (A p).lower + (padding : ℤ) ≤ (band C).upper) ∧
        ((A p).upper ≠ outerFinish → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).upper ∧ (A p).upper + (padding : ℤ) ≤ (band C).upper)) := by
  let ends := (I.product (Finset.univ : Finset Bool)).filter (fun p => isRun p.1 = false ∧
    (A p.1).endpoint p.2 ≠ if p.2 then outerFinish else outerStart)
  let rods := I.filter (fun p => isRun p = true)
  let events := ends.disjSum rods
  let source : PhysicalMovieEvent ι → EventInterval := Sum.elim
    (fun p => EventInterval.point ((A p.1).endpoint p.2)) (fun p => eventRow start finish padding (A p))
  have hEnds : ends.card ≤ 2 * I.card := by
    have h := Finset.card_le_card (Finset.filter_subset (fun p => isRun p.1 = false ∧
      (A p.1).endpoint p.2 ≠ if p.2 then outerFinish else outerStart) (I.product (Finset.univ : Finset Bool)))
    simpa [ends, Finset.card_product, Nat.mul_comm] using h
  have hCount : events.card ≤ 3 * I.card := by
    have hR := Finset.card_le_card (Finset.filter_subset (fun p => isRun p = true) I)
    simp only [events, Finset.card_disjSum]
    change rods.card ≤ I.card at hR
    omega
  have hRow (p : ι) (hp : p ∈ I) :
      (eventRow start finish padding (A p)).lower = max (start + (padding : ℤ)) (A p).lower ∧
      (eventRow start finish padding (A p)).upper = min (finish - (padding : ℤ)) (A p).upper := by
    have hBounds := hReach p hp
    have hOrder := (A p).ordered
    have h : max (start + (padding : ℤ)) (A p).lower ≤ min (finish - (padding : ℤ)) (A p).upper := by omega
    simp [eventRow, h]
  have hEnd (p : ι × Bool) (hp : p ∈ ends) :
      start + (padding : ℤ) ≤ (A p.1).endpoint p.2 ∧ (A p.1).endpoint p.2 + (padding : ℤ) ≤ finish := by
    obtain ⟨p, b⟩ := p
    obtain ⟨hp, _, he⟩ := Finset.mem_filter.mp hp
    have hi := (Finset.mem_product.mp hp).1
    have hP := hReach p hi
    have hG := hGap p hi
    cases b
    · change (A p).lower ≠ outerStart at he
      exact ⟨hG.1.resolve_left he, hP.2⟩
    · change (A p).upper ≠ outerFinish at he
      exact ⟨hP.1, hG.2.resolve_left he⟩
  have hWidth (e : PhysicalMovieEvent ι) (he : e ∈ events) : (source e).width ≤ bound := by
    cases e with
    | inl p => simpa only [source, Sum.elim_inl, EventInterval.width_point] using Nat.zero_le bound
    | inr p =>
      obtain ⟨hp, hr⟩ := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp he)
      obtain ⟨hl, hu⟩ := hRow p hp
      exact (EventInterval.IsInside.width_le ⟨hl.symm ▸ le_max_right _ _, hu.symm ▸ min_le_right _ _⟩).trans
        (hRod p hp hr)
  have hInterior (e : PhysicalMovieEvent ι) (he : e ∈ events) :
      start + (padding : ℤ) ≤ (source e).lower ∧ (source e).upper + (padding : ℤ) ≤ finish := by
    cases e with
    | inl p => exact hEnd p (Finset.inl_mem_disjSum.mp he)
    | inr p =>
      obtain ⟨hp, _⟩ := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp he)
      obtain ⟨hl, hu⟩ := hRow p hp
      change start + (padding : ℤ) ≤ (eventRow start finish padding (A p)).lower ∧
        (eventRow start finish padding (A p)).upper + (padding : ℤ) ≤ finish
      rw [hl, hu]
      omega
  obtain ⟨clusters, ordered, band, hPart, hCard, hNodup, hOrd, hSep, hBand⟩ :=
    exists_clipped_movieEventSchedule_with_clearance events source M bound padding collar hM hCollar work hWork
      start finish hPhase hWidth hInterior
  have hCluster (e : PhysicalMovieEvent ι) (he : e ∈ events) : ∃ C ∈ clusters, e ∈ C := by
    rw [← hPart.cover] at he
    exact Finset.mem_biUnion.mp he
  refine ⟨events, clusters, ordered, band, hPart, hCount, hCard, hNodup, hOrd, hSep,
    ?_, ?_, ?_⟩
  · intro C hc
    have h := hBand C hc
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
    obtain ⟨p, hp⟩ := hPart.nonempty C hc
    have ⟨hl, hu⟩ := h.2.2.2.2.2 p hp
    have ho := (source p).ordered
    have hw := (band C).width_cast
    omega
  · intro p hp hr
    obtain ⟨C, hc, hMem⟩ := hCluster (Sum.inr p) (Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, hr⟩))
    obtain ⟨hl, hu⟩ := hRow p hp
    obtain ⟨hLeft, hRight⟩ := (hBand C hc).2.2.2.2.2 (Sum.inr p) hMem
    change (band C).lower + (padding : ℤ) ≤ (eventRow start finish padding (A p)).lower at hLeft
    change (eventRow start finish padding (A p)).upper + (padding : ℤ) ≤ (band C).upper at hRight
    rw [hl] at hLeft
    rw [hu] at hRight
    refine ⟨C, hc, hMem, ?_, ?_⟩
    · split_ifs with he
      · rw [he, max_eq_left (by have h := hCuts.1; omega)] at hLeft
        have h := (hBand C hc).1
        omega
      · rw [max_eq_right ((hGap p hp).1.resolve_left he)] at hLeft
        exact hLeft
    · split_ifs with he
      · rw [he, min_eq_left (by have h := hCuts.2.2; omega)] at hRight
        have h := (hBand C hc).2.1
        omega
      · rw [min_eq_right (by have h := (hGap p hp).2.resolve_left he; omega)] at hRight
        exact hRight
  · intro p hp hr
    have hEndpoint (b : Bool) (he : (A p).endpoint b ≠ if b then outerFinish else outerStart) :
        ∃ C ∈ clusters, Sum.inl (p, b) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).endpoint b ∧
          (A p).endpoint b + (padding : ℤ) ≤ (band C).upper := by
      have hm : (p, b) ∈ ends := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, hr, he⟩
      obtain ⟨C, hc, hMem⟩ := hCluster (Sum.inl (p, b)) (Finset.inl_mem_disjSum.mpr hm)
      exact ⟨C, hc, hMem, (hBand C hc).2.2.2.2.2 (Sum.inl (p, b)) hMem⟩
    exact ⟨hEndpoint false, hEndpoint true⟩



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_physicalMovieEventSchedule_with_clearance_p2mProof_7e2fc45fad0d := @ContinuousRectangleTilings.exists_physicalMovieEventSchedule_with_clearance_p2mProof_7e2fc45fad0d
