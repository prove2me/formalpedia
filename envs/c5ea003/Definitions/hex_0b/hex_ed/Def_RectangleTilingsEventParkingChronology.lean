-- Prove2me | Definitions.hex_0b.hex_ed.Def_RectangleTilingsEventParkingChronology
-- name    : RectangleTilingsEventParkingChronology
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:08:08.833303+00:00
-- url     : https://prove2.me/theorems/0bed3dd3-1780-5e0f-a588-789815dccf3e
-- title:
--   RectangleTilingsEventParkingChronology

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows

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

def eventParkingSpan (c : Finset (PhysicalMovieEvent ι)) : EventInterval :=
  ⟨min (S.band c).lower (S.recodingInterval c).lower,
    max (S.band c).upper (S.recodingInterval c).upper,
    (min_le_left _ _).trans ((S.band c).ordered.trans (le_max_left _ _))⟩

theorem eventParkingSpan_readback (c : Finset (PhysicalMovieEvent ι)) :
    let H := S.recodingHeight
    let V := S.eventParkingSpan c
    let W := S.band c
    if S.towardCollector c then
      V.lower = W.lower ∧ V.upper = W.upper + (H : ℤ)
    else V.lower = W.lower - (H : ℤ) ∧ V.upper = W.upper := by
  intro H V W
  have h := (S.band c).ordered
  have hH := Int.natCast_nonneg S.recodingHeight
  by_cases hd : S.towardCollector c = true
  · simp only [if_pos hd, V, W, H, eventParkingSpan, recodingInterval, EventInterval.recodingWindow]
    exact ⟨min_eq_left h, max_eq_right (by omega)⟩
  · simp only [if_neg hd, V, W, H, eventParkingSpan, recodingInterval, EventInterval.recodingWindow]
    exact ⟨min_eq_right (by omega), max_eq_left h⟩

theorem eventParkingSpan_bounds (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    A.lower movie + (bottom : ℤ) ≤ (S.eventParkingSpan c).lower ∧
    (S.eventParkingSpan c).lower < (S.eventParkingSpan c).upper ∧
    (S.eventParkingSpan c).upper ≤ A.upper movie - (top : ℤ) ∧
    (S.eventParkingSpan c).width = (S.band c).width + S.recodingHeight := by
  have hEvent := S.band_bounds c hc
  have hPark := S.recodingInterval_inside c hc
  let V := S.eventParkingSpan c
  have hl : V.lower ≤ (S.band c).lower := min_le_left _ _
  have hu : (S.band c).upper ≤ V.upper := le_max_left _ _
  refine ⟨le_min hEvent.1 hPark.1, hl.trans_lt (hEvent.2.1.trans_le hu),
    max_le hEvent.2.2.1 hPark.2, ?_⟩
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, EventInterval.width_cast, EventInterval.width_cast]
  have hRead := S.eventParkingSpan_readback c
  by_cases hd : S.towardCollector c = true
  · simp only [if_pos hd] at hRead
    rw [hRead.1, hRead.2]
    ring
  · simp only [if_neg hd] at hRead
    rw [hRead.1, hRead.2]
    ring

theorem eventParkingSpan_phases (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    (S.eventParkingSpan c).lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
    (S.eventParkingSpan c).upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  obtain ⟨hL, hU⟩ := S.event_phases c hc
  obtain ⟨hPL, hPU⟩ := S.recodingInterval_phases c hc
  have h := S.eventParkingSpan_readback c
  by_cases hd : S.towardCollector c = true
  · simp only [if_pos hd] at h
    refine ⟨h.1.symm ▸ hL, ?_⟩
    simp only [recodingInterval, EventInterval.recodingWindow, if_pos hd] at hPU
    exact h.2.symm ▸ hPU
  · simp only [if_neg hd] at h
    refine ⟨?_, h.2.symm ▸ hU⟩
    simp only [recodingInterval, EventInterval.recodingWindow, if_neg hd] at hPL
    exact h.1.symm ▸ hPL



theorem eventParkingSpan_collectorPosition (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    if S.towardCollector c then (S.eventParkingSpan c).upper ≤ S.time.lo
    else S.time.lo + (length : ℤ) ≤ (S.eventParkingSpan c).lower := by
  have h := S.towardCollector_readback c hc
  have hV := S.eventParkingSpan_readback c
  have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
  have hLo : runBandLower A movie bottom (S.band c) ≤ (S.band c).lower := by
    unfold runBandLower
    split <;> omega
  have hHi : (S.band c).upper ≤ runBandUpper A movie top (S.band c) := by
    unfold runBandUpper
    split <;> omega
  by_cases hd : S.towardCollector c = true
  · simp only [if_pos hd] at hV h ⊢
    omega
  · simp only [if_neg hd] at hV h ⊢
    omega



end ContinuousRectangleTilings.ScheduledDirectionalMovie


