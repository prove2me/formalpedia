-- Prove2me | Definitions.hex_a9.hex_62.Def_RectangleTilingsAttachedCapFirstTiming
-- name    : RectangleTilingsAttachedCapFirstTiming
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:17:44.356562+00:00
-- url     : https://prove2.me/theorems/a962c346-2db0-54bf-9fac-4e5d43b8b64c
-- title:
--   RectangleTilingsAttachedCapFirstTiming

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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_d7.hex_4b.Def_RectangleTilingsMovieSubchronology
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_b2.hex_b8.Def_RectangleTilingsScheduledRunPacketReflection
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_0b.hex_ed.Def_RectangleTilingsEventParkingChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The attached backward event consumes the first complete inward chronology cell. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.UpperCapRecodingWindow

open scoped Classical

theorem attached_first_backward_timing {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
    {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (R : UpperCapRecodingWindow S) (F : S.BackwardEventChronology) (hLength : 0 < length)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : R.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower) :
    let cKey : ↥S.backwardEvents := ⟨c, Finset.mem_filter.mpr ⟨hc, hDir⟩⟩
    let C := F.timeline
    0 < C.count ∧ F.tag 0 = some cKey ∧
    S.finalOutsideCut = (S.band c).upper ∧ C.cut 1 = -R.window.lower ∧
    R.window.upper = (S.band c).lower := by
  intro cKey C
  have hSpan := S.eventParkingSpan_readback c
  simp only [hDir, Bool.false_eq_true, if_false] at hSpan
  have hEnd : S.finalOutsideCut = (S.band c).upper := by
    have hAbove := S.eventParkingSpan_le_finalOutsideCut c hc
    rcases S.finalOutsideCut_collector_or_last_backward hLength with h | ⟨d, hd, h⟩
    · have hh := S.eventParkingSpan_collectorPosition c hc
      simp only [hDir, Bool.false_eq_true, if_false] at hh
      have hPos := (S.eventParkingSpan_bounds c hc).2.1
      omega
    · obtain ⟨hd', hDir'⟩ := Finset.mem_filter.mp hd
      by_cases hdEq : d = c
      · rw [h, hdEq, hSpan.2]
      · have hdSpan := S.eventParkingSpan_readback d
        simp only [hDir', Bool.false_eq_true, if_false] at hdSpan
        have hh := hLast d hd' hdEq
        have hCOrd := (S.band c).ordered
        omega
  have hTop : R.window.upper = (S.band c).lower := by
    rw [hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
      Bool.false_eq_true, if_false]
  have hBottom : (S.eventParkingSpan c).lower = R.window.lower := by
    rw [hSpan.1, hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
      Bool.false_eq_true, if_false]
  obtain ⟨k, hk, hTag⟩ := F.original_cells cKey
  have hCell := (F.tag_read k hk cKey).mp hTag
  have hKLow : C.cut k = -S.finalOutsideCut := by
    rw [← C.cell_lower hk]
    have h := congrArg EventInterval.lower hCell
    simpa only [cKey, EventInterval.reflectTime, zero_sub, ← hEnd, hSpan.2] using h
  have hFirst : k = 0 := by
    by_contra hne
    have hp := Nat.pos_of_ne_zero hne
    have h0 := C.increasing 0 (hp.trans hk)
    have h1 := C.cut_mono hp hk.le
    rw [C.origin] at h0
    change -S.finalOutsideCut < C.cut 1 at h0
    change C.cut 1 ≤ C.cut k at h1
    exact (not_lt_of_ge hKLow.le) (h0.trans_le h1)
  subst k
  have hCut : C.cut 1 = -R.window.lower := by
    rw [← C.cell_upper hk]
    have h := congrArg EventInterval.upper hCell
    simpa only [cKey, EventInterval.reflectTime, zero_sub, hBottom] using h
  exact ⟨hk, hTag, hEnd, hCut, hTop⟩

end ContinuousRectangleTilings.UpperCapRecodingWindow


