-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledDirectionalMovie.exists_forwardEventChronology
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:19:01.187756+00:00
-- url     : https://prove2.me/submissions/5636b14f-abcb-4e98-9d34-b5b86b664487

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_0b.hex_ed.Def_RectangleTilingsEventParkingChronology
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_11.hex_cb.Thm_ContinuousRectangleTilings_exists_taggedEventChronology

/-! Literal band-endpoint chronologies retain their original event
labels.  Every noninitial gap immediately follows an original band;
there are no synthetic consecutive waiting cells.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)

theorem cut_injective_on_count {i j : ℕ} (hi : i ≤ C.count) (hj : j ≤ C.count)
    (he : C.cut i = C.cut j) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hp := C.increasing i (h.trans_le hj)
    have hm := C.cut_mono h hj
    change C.cut (i + 1) ≤ C.cut j at hm
    omega
  · have hp := C.increasing j (h.trans_le hi)
    have hm := C.cut_mono h hi
    change C.cut (j + 1) ≤ C.cut i at hm
    omega

theorem cell_index_of_lower_eq {i j : ℕ} (hi : i < C.count) (hj : j < C.count)
    (he : (C.cell i).lower = (C.cell j).lower) : i = j := by
  rw [C.cell_lower hi, C.cell_lower hj] at he
  exact C.cut_injective_on_count hi.le hj.le he



end LiteralMovieChronology



end ContinuousRectangleTilings

end

/-! Select each real recoding collar on the collector-facing side of its
original physical band. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





















theorem distinct_event_order_with_recoding (C D : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hD : D ∈ S.clusters) (hne : C ≠ D) :
    (S.band C).upper + 2 * (S.recodingHeight : ℤ) < (S.band D).lower ∨
      (S.band D).upper + 2 * (S.recodingHeight : ℤ) < (S.band C).lower := by
  have hMem (p : Finset (PhysicalMovieEvent ι)) (hp : p ∈ S.clusters) : p ∈ S.ordered := by
    rw [← S.order_cover, List.mem_toFinset] at hp
    exact hp
  obtain ⟨j, hj, hLeft⟩ := List.getElem_of_mem (hMem C hC)
  obtain ⟨k, hk, hRight⟩ := List.getElem_of_mem (hMem D hD)
  have ne : j ≠ k := by
    intro h
    subst k
    exact hne (hLeft.symm.trans hRight)
  rcases lt_or_gt_of_ne ne with h | h
  · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated j k hj hk h
    rw [hLeft, hRight] at ho
    exact Or.inl ho
  · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated k j hk hj h
    rw [hLeft, hRight] at ho
    exact Or.inr ho



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The original event and its complete adjacent parking collar
form one indivisible chronological cell. The collector keeps its
literal original faces. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)









theorem eventParkingSpan_order (c d : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hd : d ∈ S.clusters) (hne : c ≠ d) :
    (S.eventParkingSpan c).Separated (S.eventParkingSpan d) := by
  have hH := Int.natCast_nonneg S.recodingHeight
  have limits (p : Finset (PhysicalMovieEvent ι)) :
      (S.band p).lower - (S.recodingHeight : ℤ) ≤ (S.eventParkingSpan p).lower ∧
      (S.eventParkingSpan p).upper ≤ (S.band p).upper + (S.recodingHeight : ℤ) := by
    have h := S.eventParkingSpan_readback p
    by_cases hp : S.towardCollector p = true
    · simp only [if_pos hp] at h
      omega
    · simp only [if_neg hp] at h
      omega
  have hC := limits c
  have hD := limits d
  rcases S.distinct_event_order_with_recoding c d hc hd hne with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)





end ContinuousRectangleTilings.ScheduledDirectionalMovie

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

theorem initialOutsideCut_le_band (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    S.initialOutsideCut ≤ (S.band c).lower :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩))



theorem initialOutsideCut_phase : S.initialOutsideCut ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  have hm := Finset.min'_mem (insert S.time.lo (S.clusters.image fun c => (S.band c).lower)) (by simp)
  change S.initialOutsideCut ∈ insert S.time.lo (S.clusters.image fun c => (S.band c).lower) at hm
  rcases Finset.mem_insert.mp hm with h | hm
  · rw [h]
    exact S.time.lower_phase
  · obtain ⟨c, hc, h⟩ := Finset.mem_image.mp hm
    rw [← h]
    exact (S.event_phases c hc).1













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

/-! The bootstrap ends at the first actual forward event, with its
complete parking span still untouched, or directly at the collector
when no event occurs on that side.
-/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



theorem initialOutsideCut_collector_or_first_forward (hLength : 0 < length) :
    S.initialOutsideCut = S.time.lo ∨
      ∃ c ∈ S.clusters, S.towardCollector c = true ∧
        S.initialOutsideCut = (S.band c).lower ∧
        S.initialOutsideCut = (S.eventParkingSpan c).lower ∧
        ∀ d ∈ S.clusters, S.initialOutsideCut ≤ (S.eventParkingSpan d).lower := by
  by_cases hCollector : S.initialOutsideCut = S.time.lo
  · exact Or.inl hCollector
  have hm := Finset.min'_mem (insert S.time.lo (S.clusters.image fun c => (S.band c).lower)) (by simp)
  change S.initialOutsideCut ∈ insert S.time.lo (S.clusters.image fun c => (S.band c).lower) at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact (hCollector he).elim
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
  have direction (d : Finset (PhysicalMovieEvent ι)) (hd : d ∈ S.clusters)
      (hCut : S.initialOutsideCut = (S.band d).lower) : S.towardCollector d = true := by
    cases hs : S.towardCollector d
    · have hPosition := S.eventParkingSpan_collectorPosition d hd
      simp only [hs, Bool.false_eq_true, if_false] at hPosition
      have hLower : (S.eventParkingSpan d).lower ≤ (S.band d).lower := min_le_left _ _
      have hFirst := S.initialOutsideCut_le_collector
      have hPos := Int.natCast_pos.mpr hLength
      omega
    · rfl
  have hDir := direction c hc he.symm
  have hRead := S.eventParkingSpan_readback c
  simp only [if_pos hDir] at hRead
  refine Or.inr ⟨c, hc, hDir, he.symm, he.symm.trans hRead.1.symm, ?_⟩
  intro d hd
  cases hs : S.towardCollector d
  · have hPosition := S.eventParkingSpan_collectorPosition d hd
    simp only [hs, Bool.false_eq_true, if_false] at hPosition
    have hFirst := S.initialOutsideCut_le_collector
    have hNonneg := Int.natCast_nonneg length
    omega
  · have h := S.eventParkingSpan_readback d
    simp only [if_pos hs] at h
    rw [h.1]
    exact S.initialOutsideCut_le_band d hd



end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

/-! The actual forward suffix starts after the proved lower bootstrap
and ends at the literal collector.  Every event cell carries its
original cluster tag, and every gap has an immediately preceding event.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





theorem exists_forwardEventChronology_p2mProof_3c70fde06da2 (hLength : 0 < length) : Nonempty (ForwardEventChronology S) := by
  let F := S.forwardEvents
  have hMem (c : Finset (PhysicalMovieEvent ι)) : c ∈ F ↔ c ∈ S.clusters ∧ S.towardCollector c = true := Finset.mem_filter
  have hBand (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ F) :
      S.initialOutsideCut ≤ (S.eventParkingSpan c).lower ∧
      (S.eventParkingSpan c).lower < (S.eventParkingSpan c).upper ∧ (S.eventParkingSpan c).upper ≤ S.time.lo := by
    obtain ⟨hc, hd⟩ := (hMem c).mp hc
    have hRead := S.eventParkingSpan_readback c
    simp only [if_pos hd] at hRead
    have hPosition := S.eventParkingSpan_collectorPosition c hc
    simp only [if_pos hd] at hPosition
    exact ⟨hRead.1.symm ▸ S.initialOutsideCut_le_band c hc, (S.eventParkingSpan_bounds c hc).2.1, hPosition⟩
  have hPhase (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ F) :
      (S.eventParkingSpan c).lower ≡ S.initialOutsideCut [ZMOD (M : ℤ)] ∧
        (S.eventParkingSpan c).upper ≡ S.initialOutsideCut [ZMOD (M : ℤ)] := by
    have h := S.eventParkingSpan_phases c ((hMem c).mp hc).1
    exact ⟨h.1.trans S.initialOutsideCut_phase.symm, h.2.trans S.initialOutsideCut_phase.symm⟩
  have hApart : (F : Set _).Pairwise fun c d => (S.eventParkingSpan c).Separated (S.eventParkingSpan d) :=
    fun _ hc _ hd hne => S.eventParkingSpan_order _ _ ((hMem _).mp hc).1 ((hMem _).mp hd).1 hne
  obtain ⟨C, hCount, hCells, hPrevious⟩ := exists_taggedEventChronology F S.eventParkingSpan S.initialOutsideCut S.time.lo M
    S.initialOutsideCut_le_collector (S.time.lower_phase.trans S.initialOutsideCut_phase.symm) hBand hPhase hApart
  have hUnique {c d : ↥F} (he : S.eventParkingSpan c.val = S.eventParkingSpan d.val) : c = d := by
    apply Subtype.ext
    by_contra hn
    have hp := hApart c.property d.property hn
    have hPos := (hBand c.val c.property).2.1
    rw [he] at hPos
    rcases hp with hp | hp <;> rw [he] at hp <;> omega
  let tag (k : ℕ) : Option ↥F := if h : ∃ c : ↥F, C.cell k = S.eventParkingSpan c.val then some h.choose else none
  have hTag (k : ℕ) (c : ↥F) : tag k = some c ↔ C.cell k = S.eventParkingSpan c.val := by
    constructor
    · intro he
      unfold tag at he
      split at he
      · rename_i h
        have hc : h.choose = c := Option.some.inj he
        exact hc ▸ h.choose_spec
      · contradiction
    · intro he
      have h : ∃ c : ↥F, C.cell k = S.eventParkingSpan c.val := ⟨c, he⟩
      have hc : h.choose = c := hUnique (h.choose_spec.symm.trans he)
      simp only [tag, dif_pos h, hc]
  have hGap (k : ℕ) : tag k = none ↔ ∀ c ∈ F, C.cell k ≠ S.eventParkingSpan c := by
    constructor
    · intro he c hc hCell
      have hs := (hTag k ⟨c, hc⟩).mpr hCell
      rw [he] at hs
      contradiction
    · intro hn
      unfold tag
      split
      · rename_i h
        exact (hn h.choose.val h.choose.property h.choose_spec).elim
      · rfl
  have hFirst (hPos : 0 < C.count) : ∃ c : ↥F, C.cell 0 = S.eventParkingSpan c.val := by
    have hStrict : S.initialOutsideCut < S.time.lo := by
      have h0 := C.increasing 0 hPos
      have hm := C.cut_mono hPos le_rfl
      change C.cut (0 + 1) ≤ C.cut C.count at hm
      rw [C.origin] at h0
      rw [C.final] at hm
      exact h0.trans_le hm
    rcases S.initialOutsideCut_collector_or_first_forward hLength with he | ⟨c, hc, hd, _, hLower, _⟩
    · omega
    · have hcF : c ∈ F := (hMem c).mpr ⟨hc, hd⟩
      obtain ⟨j, hj, hRead⟩ := hCells c hcF
      have hLo : (C.cell 0).lower = (C.cell j).lower := by
        rw [C.cell_lower hPos, C.origin, hRead]
        exact hLower
      have hj0 : 0 = j := C.cell_index_of_lower_eq hPos hj hLo
      exact ⟨⟨c, hcF⟩, hj0.symm ▸ hRead⟩
  refine ⟨{
    timeline := C
    tag := tag
    count_le := hCount
    tag_read := fun k _ c => hTag k c
    gap_read := fun k _ => hGap k
    original_cells := ?_
    gap_previous := ?_
    empty_iff := ?_ }⟩
  · intro c
    obtain ⟨k, hk, hRead⟩ := hCells c.val c.property
    exact ⟨k, hk, (hTag k c).mpr hRead⟩
  · intro k hk hNone
    have hkPos : 0 < k := by
      by_contra! hz
      have he : k = 0 := by omega
      obtain ⟨c, hc⟩ := hFirst (by omega)
      subst k
      exact (hGap 0).mp hNone c.val c.property hc
    obtain ⟨c, hc, hCell⟩ := hPrevious k hk hkPos ((hGap k).mp hNone)
    exact ⟨hkPos, ⟨⟨c, hc⟩, (hTag (k - 1) ⟨c, hc⟩).mpr hCell⟩⟩
  · constructor
    · intro hz
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨k, hk, _⟩ := hCells c hc
      omega
    · intro hz
      by_contra! hn
      obtain ⟨c, _⟩ := hFirst (Nat.pos_of_ne_zero hn)
      exact Finset.notMem_empty c.val (hz ▸ c.property)

end ContinuousRectangleTilings.ScheduledDirectionalMovie

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledDirectionalMovie.exists_forwardEventChronology_p2mProof_3c70fde06da2 := @ContinuousRectangleTilings.ScheduledDirectionalMovie.exists_forwardEventChronology_p2mProof_3c70fde06da2
