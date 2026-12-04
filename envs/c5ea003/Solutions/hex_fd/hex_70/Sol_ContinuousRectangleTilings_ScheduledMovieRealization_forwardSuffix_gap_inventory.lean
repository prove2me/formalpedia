-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.forwardSuffix_gap_inventory
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:21:56.243781+00:00
-- url     : https://prove2.me/submissions/b3fd72ef-5839-4002-b658-0682e39ffcce

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_fa.hex_17.Def_RectangleTilingsRealizedOutsideWaitingReadback
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_0b.hex_ed.Def_RectangleTilingsEventParkingChronology
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Theorems.hex_ab.hex_64.Thm_ContinuousRectangleTilings_exists_scheduledWaitingInventory

/-!
# Literal chronological cells of the actual movie cut grid

Increasing actual cut levels give a bounded finite chronology. Every
reserved event or collector interval is retained whole, and every cell
has its literal periodic height and adjacent physical endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)







theorem cell_positive {k : ℕ} (hk : k < C.count) : (C.cell k).lower < (C.cell k).upper := by
  rw [C.cell_lower hk, C.cell_upper hk]
  exact C.increasing k hk



















end LiteralMovieChronology







end ContinuousRectangleTilings

end

/-! Recoding and waiting windows use the actual stationary physical data. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem stationaryInventory_of_clearInterval (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (hInside : A.lower movie + (bottom : ℤ) ≤ start ∧ start + (height : ℤ) ≤ A.upper movie - (top : ℤ))
    (hClear : ∀ C ∈ S.clusters, (S.band C).upper ≤ start ∨ start + (height : ℤ) ≤ (S.band C).lower)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    Nonempty (ScheduledWaitingInventory P A I B movie minimum bound clearance kind start height) := by
  refine exists_scheduledWaitingInventory A I B movie M minimum bound clearance kind S.clusters S.band
    (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) start height S.padding
    hHeight ⟨by omega, hInside.1, hInside.2, by omega⟩ hClear hGeom hSep hZero ?_ ?_
  · intro p hp hr
    obtain ⟨D, hD, _, hl, hu⟩ := S.run_events p hp hr
    exact ⟨D, hD, hl, hu⟩
  · intro p hp hr
    constructor
    · intro he
      obtain ⟨D, hD, _, hl, hu⟩ := (S.regular_events p hp hr).1 he
      exact ⟨D, hD, by omega, by omega⟩
    · intro he
      obtain ⟨D, hD, _, hl, hu⟩ := (S.regular_events p hp hr).2 he
      exact ⟨D, hD, by omega, by omega⟩



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Continuing source lanes preserve their literal cells and charge in
an actual scheduled waiting gap. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem LiteralMovieChronology.distinct_cells_apart
    {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)
    {i j : ℕ} (hi : i < C.count) (hj : j < C.count) (hne : i ≠ j) :
    (C.cell i).upper ≤ (C.cell j).lower ∨ (C.cell j).upper ≤ (C.cell i).lower := by
  rw [C.cell_lower hi, C.cell_upper hi, C.cell_lower hj, C.cell_upper hj]
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (C.cut_mono (Nat.succ_le_of_lt h) (Nat.le_of_lt hj))
  · exact Or.inr (C.cut_mono (Nat.succ_le_of_lt h) (Nat.le_of_lt hi))

/-- A chronology cell that is not an actual event cell is automatically
clear of every retained physical band. -/
theorem LiteralMovieChronology.non_event_cell_clear {β : Type}
    {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)
    (bands : Finset β) (band : β → EventInterval)
    (hEvents : ∀ b ∈ bands, ∃ j < C.count, C.cell j = band b)
    (k : ℕ) (hk : k < C.count) (hNot : ∀ b ∈ bands, C.cell k ≠ band b) :
    ∀ b ∈ bands, (band b).upper ≤ (C.cell k).lower ∨ (C.cell k).upper ≤ (band b).lower := by
  intro b hb
  obtain ⟨j, hj, he⟩ := hEvents b hb
  have hne : j ≠ k := by intro h; subst j; exact hNot b hb he
  simpa only [he] using C.distinct_cells_apart hj hk hne





end ContinuousRectangleTilings

end

/-! The actual first outside cut is the first original core or the
literal collector.  A positive gap before it has no complete run
wrappers, including in the lower cap, and has one exact stationary
physical inventory all the way from the ambient lower face.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



theorem initialOutsideCut_le_collector : S.initialOutsideCut ≤ S.time.lo :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)



theorem initialOutsideCut_bounds :
    A.lower movie + (bottom : ℤ) ≤ S.initialOutsideCut ∧ S.initialOutsideCut ≤ A.upper movie - (top : ℤ) := by
  constructor
  · apply Finset.le_min'
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact S.time.within.1
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      exact (S.band_bounds c hc).1
  · exact S.initialOutsideCut_le_collector.trans (by have h := S.time.within.2; omega)















end ScheduledDirectionalMovie

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)



end ScheduledMovieRealization

end ContinuousRectangleTilings

end

/-! The stationary mask of a gap in the actual forward suffix is
exactly the last lattice slice of its preceding event block, for the
same complete physical and original-key bridge world.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical





namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem forwardSuffix_gap_inventory_p2mProof_8f51ac9a39a1
    (F : S.ForwardEventChronology) (k : ℕ) (hk : k < F.timeline.count) (hGap : F.tag k = none)
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0) :
    ∃ V : ScheduledWaitingInventory P A I B movie minimum bound clearance kind
      ((F.timeline.cell k).lower - 1) ((F.timeline.cell k).width + 1),
      let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
      maskedMovieSlice movie ((F.timeline.cell k).lower - 1) W.wrappedPhysical
        (projectedLatticeBox A movie).finsetCells = physical ∧
      W.wrappedPhysical ∩ extrudedRegion movie (F.timeline.cell k).lower (F.timeline.cell k).width
        (projectedLatticeBox A movie).finsetCells =
          extrudedRegion movie (F.timeline.cell k).lower (F.timeline.cell k).width physical := by
  let C := F.timeline
  change k < C.count at hk
  have hPositive := C.cell_positive hk
  have hWidth := (C.cell k).width_cast
  have hBounds := C.cell_bounds hk
  obtain ⟨hkPos, _⟩ := F.gap_previous k hk hGap
  have hSlack : A.lower movie + (bottom : ℤ) ≤ (C.cell k).lower - 1 := by
    have h0 := C.increasing 0 (hkPos.trans hk)
    have hm := C.cut_mono hkPos hk.le
    change C.cut (0 + 1) ≤ C.cut k at hm
    rw [C.origin] at h0
    have hc := C.cell_lower hk
    have hs := S.initialOutsideCut_bounds.1
    omega
  have hEvents (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.forwardEvents) :
      ∃ j < C.count, C.cell j = S.eventParkingSpan c := by
    obtain ⟨j, hj, ht⟩ := F.original_cells ⟨c, hc⟩
    exact ⟨j, hj, (F.tag_read j hj ⟨c, hc⟩).mp ht⟩
  have hClearForward := C.non_event_cell_clear S.forwardEvents S.eventParkingSpan hEvents k hk
    ((F.gap_read k hk).mp hGap)
  have hClear : ∀ c ∈ S.clusters, (S.band c).upper ≤ (C.cell k).lower - 1 ∨ (C.cell k).upper ≤ (S.band c).lower := by
    intro c hc
    cases hd : S.towardCollector c
    · have hp := S.eventParkingSpan_collectorPosition c hc
      simp only [hd, Bool.false_eq_true, if_false] at hp
      have hl : (S.eventParkingSpan c).lower ≤ (S.band c).lower := min_le_left _ _
      have hn := Int.natCast_nonneg length
      exact Or.inr (by omega)
    · have hcF : c ∈ S.forwardEvents := Finset.mem_filter.mpr ⟨hc, hd⟩
      rcases hClearForward c hcF with h | h
      · have hr := S.eventParkingSpan_readback c
        simp only [if_pos hd] at hr
        have hp := Int.natCast_pos.mpr hCollar
        exact Or.inl (by omega)
      · exact Or.inr (h.trans (min_le_left _ _))
  have hEnd : (C.cell k).lower - 1 + (((C.cell k).width + 1 : ℕ) : ℤ) = (C.cell k).upper := by
    push_cast
    omega
  have hInside : A.lower movie + (bottom : ℤ) ≤ (C.cell k).lower - 1 ∧
      (C.cell k).lower - 1 + (((C.cell k).width + 1 : ℕ) : ℤ) ≤ A.upper movie - (top : ℤ) := by
    rw [hEnd]
    exact ⟨hSlack, hBounds.2.trans (by have h := S.time.within.2; omega)⟩
  have hClear' : ∀ c ∈ S.clusters, (S.band c).upper ≤ (C.cell k).lower - 1 ∨
      (C.cell k).lower - 1 + (((C.cell k).width + 1 : ℕ) : ℤ) ≤ (S.band c).lower := by
    rw [hEnd]
    exact hClear
  obtain ⟨V⟩ := S.stationaryInventory_of_clearInterval ((C.cell k).lower - 1) ((C.cell k).width + 1)
    (Nat.succ_pos _) hInside hClear' minimum bound clearance hGeom hSep hZero
  let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
  have hPhysical : physical ⊆ (projectedLatticeBox A movie).finsetCells :=
    Finset.biUnion_subset.mpr fun p hp => (V.nested p hp).finsetCells_subset
  have hRead := (W.wrappedPhysical_eventFreeGap_readback _ _ hInside hClear').trans V.reserve_readback.symm
  refine ⟨V, ?_, ?_⟩
  · have hs := congrArg (projectedRegionSlice movie ((C.cell k).lower - 1)) hRead
    rw [projectedRegionSlice_clippedSlab movie ((C.cell k).lower - 1) _ _ _ _
      ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr (Nat.succ_pos _))⟩] at hs
    exact hs.trans (by
      ext x
      exact (mem_projectedRegionSlice_extrudedRegion movie ((C.cell k).lower - 1) ((C.cell k).lower - 1)
        ((C.cell k).width + 1) physical x).trans
          (and_iff_right ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr (Nat.succ_pos _))⟩))
  · ext u
    constructor
    · intro hu
      obtain ⟨hW, hu⟩ := Finset.mem_inter.mp hu
      obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      change (C.cell k).lower ≤ u movie at hl
      change u movie < (C.cell k).lower + ((C.cell k).width : ℤ) at hh
      have he : u ∈ W.wrappedPhysical ∩ extrudedRegion movie ((C.cell k).lower - 1)
          ((C.cell k).width + 1) (projectedLatticeBox A movie).finsetCells :=
        Finset.mem_inter.mpr ⟨hW, (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, by omega, hb⟩⟩
      rw [hRead] at he
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, ((mem_extrudedRegion _ _ _ _ _).mp he).2.2⟩
    · intro hu
      obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      change (C.cell k).lower ≤ u movie at hl
      change u movie < (C.cell k).lower + ((C.cell k).width : ℤ) at hh
      have he : u ∈ extrudedRegion movie ((C.cell k).lower - 1) ((C.cell k).width + 1) physical :=
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, by omega, hp⟩
      rw [← hRead] at he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hp⟩⟩



end ScheduledMovieRealization

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.forwardSuffix_gap_inventory_p2mProof_8f51ac9a39a1 := @ContinuousRectangleTilings.ScheduledMovieRealization.forwardSuffix_gap_inventory_p2mProof_8f51ac9a39a1
