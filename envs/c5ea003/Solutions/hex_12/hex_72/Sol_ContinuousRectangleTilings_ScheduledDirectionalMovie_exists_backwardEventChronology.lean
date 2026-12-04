-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledDirectionalMovie.exists_backwardEventChronology
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:28:35.60009+00:00
-- url     : https://prove2.me/submissions/a8a2c64d-f29a-4b1b-a7cf-cb0fec895e33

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
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_b2.hex_b8.Def_RectangleTilingsScheduledRunPacketReflection
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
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

/-! The right-hand chronology is enumerated in the direction toward
the collector, retaining original cluster tags.  Its clock is a literal
reflection of time, not an assumed reflected scheduler.  The terminal
cut is the last original event or the actual collector upper face.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





















theorem exists_backwardEventChronology_p2mProof_1ea127e03007 (hLength : 0 < length) : Nonempty (BackwardEventChronology S) := by
  let F := S.backwardEvents
  let span := fun c => (S.eventParkingSpan c).reflectTime 0
  have hMem (c : Finset (PhysicalMovieEvent ι)) : c ∈ F ↔ c ∈ S.clusters ∧ S.towardCollector c = false := Finset.mem_filter
  have hBand (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ F) :
      -S.finalOutsideCut ≤ (span c).lower ∧ (span c).lower < (span c).upper ∧
        (span c).upper ≤ -(S.time.lo + (length : ℤ)) := by
    obtain ⟨hc, hd⟩ := (hMem c).mp hc
    have hFinal := S.eventParkingSpan_le_finalOutsideCut c hc
    have hp := (S.eventParkingSpan_bounds c hc).2.1
    have hPosition := S.eventParkingSpan_collectorPosition c hc
    simp only [hd, Bool.false_eq_true, if_false] at hPosition
    dsimp only [span, EventInterval.reflectTime]
    omega
  have hPhase (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ F) :
      (span c).lower ≡ -S.finalOutsideCut [ZMOD (M : ℤ)] ∧
        (span c).upper ≡ -S.finalOutsideCut [ZMOD (M : ℤ)] := by
    have h := S.eventParkingSpan_phases c ((hMem c).mp hc).1
    change 0 - _ ≡ -S.finalOutsideCut [ZMOD (M : ℤ)] ∧ 0 - _ ≡ -S.finalOutsideCut [ZMOD (M : ℤ)]
    simpa only [zero_sub] using
      And.intro (h.2.trans S.finalOutsideCut_phase.symm).neg (h.1.trans S.finalOutsideCut_phase.symm).neg
  have hApart : (F : Set _).Pairwise fun c d => (span c).Separated (span d) := by
    intro c hc d hd hne
    have h := S.eventParkingSpan_order c d ((hMem c).mp hc).1 ((hMem d).mp hd).1 hne
    dsimp only [EventInterval.Separated, span, EventInterval.reflectTime] at *
    omega
  obtain ⟨C, hCount, hCells, hPrevious⟩ := exists_taggedEventChronology F span
    (-S.finalOutsideCut) (-(S.time.lo + (length : ℤ))) M (neg_le_neg S.collector_le_finalOutsideCut)
    (S.time.upper_phase.trans S.finalOutsideCut_phase.symm).neg hBand hPhase hApart
  have hUnique {c d : ↥F} (he : span c.val = span d.val) : c = d := by
    apply Subtype.ext
    by_contra hn
    have hp := hApart c.property d.property hn
    have hPos := (hBand c.val c.property).2.1
    rw [he] at hPos
    rcases hp with hp | hp <;> rw [he] at hp <;> omega
  let tag (k : ℕ) : Option ↥F := if h : ∃ c : ↥F, C.cell k = span c.val then some h.choose else none
  have hTag (k : ℕ) (c : ↥F) : tag k = some c ↔ C.cell k = span c.val := by
    constructor
    · intro he
      unfold tag at he
      split at he
      · rename_i h
        have hc : h.choose = c := Option.some.inj he
        exact hc ▸ h.choose_spec
      · contradiction
    · intro he
      have h : ∃ c : ↥F, C.cell k = span c.val := ⟨c, he⟩
      have hc : h.choose = c := hUnique (h.choose_spec.symm.trans he)
      simp only [tag, dif_pos h, hc]
  have hGap (k : ℕ) : tag k = none ↔ ∀ c ∈ F, C.cell k ≠ span c := by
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
  have hFirst (hPos : 0 < C.count) : ∃ c : ↥F, C.cell 0 = span c.val := by
    have hStrict : -S.finalOutsideCut < -(S.time.lo + (length : ℤ)) := by
      have h0 := C.increasing 0 hPos
      have hm := C.cut_mono hPos le_rfl
      change C.cut (0 + 1) ≤ C.cut C.count at hm
      rw [C.origin] at h0
      rw [C.final] at hm
      exact h0.trans_le hm
    rcases S.finalOutsideCut_collector_or_last_backward hLength with he | ⟨c, hc, hUpper⟩
    · omega
    · obtain ⟨j, hj, hRead⟩ := hCells c hc
      have hLo : (C.cell 0).lower = (C.cell j).lower := by
        rw [C.cell_lower hPos, C.origin, hRead]
        dsimp only [span, EventInterval.reflectTime]
        omega
      have hj0 : 0 = j := C.cell_index_of_lower_eq hPos hj hLo
      exact ⟨⟨c, hc⟩, hj0.symm ▸ hRead⟩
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

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledDirectionalMovie.exists_backwardEventChronology_p2mProof_1ea127e03007 := @ContinuousRectangleTilings.ScheduledDirectionalMovie.exists_backwardEventChronology_p2mProof_1ea127e03007
