-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_directionalMovieSchedule_with_clearance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:15:42.203482+00:00
-- url     : https://prove2.me/submissions/619fb541-8be5-4519-95be-1dfc6b929cf9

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_b8.hex_61.Def_RectangleTilingsDirectionalMovieSchedule
import Definitions.hex_1e.hex_c4.Def_RectangleTilingsStationaryMovieInterval
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Theorems.hex_9c.hex_ad.Thm_ContinuousRectangleTilings_exists_physicalMovieEventSchedule_with_clearance

/-! Instantiate the periodic event schedule directly on admissible directional holes. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings



/-- All endpoints are the literal endpoints of the physical holes.
The physical minimum provides the cap buffers before the hole count
and bounded widths determine a band budget. -/
theorem exists_directionalMovieSchedule_with_clearance_p2mProof_3c9f98e30a36 {ι : Type*} [DecidableEq ι]
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M : ℕ+) (kind : ι → DirectionalHoleKind movie)
    (g₀ bound clearance bottom top padding collar count : ℕ) (work : ℕ → ℕ)
    (hCollar : (M : ℕ) ∣ collar)
    (hWork : Monotone work) (hCount : I.card ≤ count)
    (hMin : max bottom top + padding ≤ g₀)
    (hSize : ((bottom + top + 2 * padding : ℕ) : ℤ) ≤ ambient.upper movie - ambient.lower movie)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible ambient (B p) movie (M : ℕ) g₀ bound clearance (kind p))
    (hPhase : (M : ℤ) ∣ (ambient.upper movie - ambient.lower movie) - ((bottom + top : ℕ) : ℤ)) :
    let start := ambient.lower movie + (bottom : ℤ)
    let finish := ambient.upper movie - (top : ℤ)
    ∃ (events : Finset (PhysicalMovieEvent ι)) (clusters : Finset (Finset (PhysicalMovieEvent ι)))
      (ordered : List (Finset (PhysicalMovieEvent ι))) (band : Finset (PhysicalMovieEvent ι) → EventInterval),
      IsEventPartition events clusters ∧ clusters.card ≤ 3 * count ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun C D => (band C).upper + 2 * (collar : ℤ) < (band D).lower) ∧
      (∀ C ∈ clusters, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound bound (padding + collar) (M : ℕ) work (3 * count) ∧
        2 * padding ≤ (band C).width) ∧
      (∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
        (if (B p).lower movie = ambient.lower movie then (band C).lower = start
          else (band C).lower + (padding : ℤ) ≤ (B p).lower movie) ∧
        (if (B p).upper movie = ambient.upper movie then (band C).upper = finish
          else (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) ∧
      (∀ p ∈ I, (kind p).isBaseRun = false →
        (((B p).lower movie ≠ ambient.lower movie) → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (B p).lower movie ∧ (B p).lower movie + (padding : ℤ) ≤ (band C).upper) ∧
        (((B p).upper movie ≠ ambient.upper movie) → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (B p).upper movie ∧ (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) := by
  intro start finish
  let A (p : ι) := if hp : p ∈ I then (B p).movieInterval movie ((hGeom p hp).nested movie).2.1
    else EventInterval.point (ambient.lower movie)
  have hLo (p : ι) (hp : p ∈ I) : (A p).lower = (B p).lower movie := by
    simp only [A, dif_pos hp, HalfOpenLatticeBox.movieInterval]
  have hHi (p : ι) (hp : p ∈ I) : (A p).upper = (B p).upper movie := by
    simp only [A, dif_pos hp, HalfOpenLatticeBox.movieInterval]
  have hb : (bottom : ℤ) + (padding : ℤ) ≤ (g₀ : ℤ) := by
    have h : bottom + padding ≤ g₀ := (Nat.add_le_add_right (le_max_left _ _) _).trans hMin
    exact_mod_cast h
  have ht : (top : ℤ) + (padding : ℤ) ≤ (g₀ : ℤ) := by
    have h : top + padding ≤ g₀ := (Nat.add_le_add_right (le_max_right _ _) _).trans hMin
    exact_mod_cast h
  have hInside : ambient.lower movie ≤ start ∧
      start + 2 * (padding : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie := by
    dsimp only [start, finish]
    push_cast at hSize
    omega
  have hPhase' : finish ≡ start [ZMOD (M : ℤ)] := by
    have h : (M : ℤ) ∣ finish - start := by
      dsimp only [finish, start]
      push_cast at hPhase
      convert hPhase using 1
      ring
    exact (Int.modEq_iff_dvd.mpr h).symm
  have hPhysical (p : ι) (hp : p ∈ I) :
      ambient.lower movie ≤ (A p).lower ∧ (A p).upper ≤ ambient.upper movie := by
    rw [hLo p hp, hHi p hp]
    exact ⟨((hGeom p hp).nested movie).1, ((hGeom p hp).nested movie).2.2⟩
  have hEndGap (p : ι) (hp : p ∈ I) :
      ((B p).lower movie = ambient.lower movie ∨ (g₀ : ℤ) ≤ (B p).lower movie - ambient.lower movie) ∧
      ((B p).upper movie = ambient.upper movie ∨ (g₀ : ℤ) ≤ ambient.upper movie - (B p).upper movie) := by
    have h := (hGeom p hp).boundary_gaps movie
    simpa only [DirectionalHoleKind.requiredGap.eq_def, if_pos rfl, if_true] using h
  have hGap (p : ι) (hp : p ∈ I) :
      ((A p).lower = ambient.lower movie ∨ start + (padding : ℤ) ≤ (A p).lower) ∧
      ((A p).upper = ambient.upper movie ∨ (A p).upper + (padding : ℤ) ≤ finish) := by
    rw [hLo p hp, hHi p hp]
    have h := hEndGap p hp
    dsimp only [start, finish]
    exact ⟨h.1.imp id (fun h => by omega), h.2.imp id (fun h => by omega)⟩
  have hReach (p : ι) (hp : p ∈ I) :
      start + (padding : ℤ) ≤ (A p).upper ∧ (A p).lower + (padding : ℤ) ≤ finish := by
    rw [hLo p hp, hHi p hp]
    have hF := hEndGap p hp
    have hW := (hGeom p hp).minimum_width movie
    dsimp only [start, finish]
    rcases hF.1 with h | h <;> rcases hF.2 with hh | hh <;> omega
  have hRun (p : ι) (hp : p ∈ I) (hr : (kind p).isBaseRun = true) : (A p).width ≤ bound := by
    apply Int.ofNat_le.mp
    rw [(A p).width_cast, hLo p hp, hHi p hp]
    have h := (hGeom p hp).side_condition
    cases hk : kind p with
    | bounded => simp [hk, DirectionalHoleKind.isBaseRun] at hr
    | movieLong => simp [hk, DirectionalHoleKind.isBaseRun] at hr
    | baseRun axis hne =>
      rw [hk] at h
      exact h.2 movie (Ne.symm hne)
  obtain ⟨events, clusters, ordered, band, hPart, hEvents, hCl, hDistinct, hList, hOrder, hBands, hRuns, hEnds⟩ :=
    exists_physicalMovieEventSchedule_with_clearance I (fun p => (kind p).isBaseRun) A (ambient.lower movie)
      (ambient.upper movie) start finish M bound padding collar M.pos hCollar work hWork hPhase' hInside
      hPhysical hGap hReach hRun
  have hE : events.card ≤ 3 * count := hEvents.trans (Nat.mul_le_mul_left _ hCount)
  refine ⟨events, clusters, ordered, band, hPart, hCl.trans hE, hDistinct, hList, hOrder, ?_, ?_, ?_⟩
  · intro C hc
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hBands C hc
    exact ⟨h₁, h₂, h₃, h₄, h₅.trans (eventClusterWorkBound_mono bound (padding + collar) M hWork hE), h₆⟩
  · intro p hp h
    simpa only [hLo p hp, hHi p hp] using hRuns p hp h
  · intro p hp h
    simpa only [hLo p hp, hHi p hp] using hEnds p hp h



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_directionalMovieSchedule_with_clearance_p2mProof_3c9f98e30a36 := @ContinuousRectangleTilings.exists_directionalMovieSchedule_with_clearance_p2mProof_3c9f98e30a36
