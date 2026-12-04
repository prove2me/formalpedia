-- Prove2me | solution 1 for ContinuousRectangleTilings.MiddleCollectorNumerics.exists_seed_of_positions
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:43:58.498694+00:00
-- url     : https://prove2.me/submissions/a7ec24a3-ad36-42dc-87e5-198359d3d159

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
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_90.hex_5e.Def_RectangleTilingsActiveConstructedTwoEndedCollector
import Theorems.hex_7c.hex_4c.Thm_ContinuousRectangleTilings_exists_phaseTransportWindow

/-! Read the exact normal intervals of movie clips into the phase processor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings



namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}













theorem normalLength_dvd (C : PeriodicMovieClip M movie) : (M : ℕ) ∣ C.normalLength := by
  apply Int.natCast_dvd_natCast.mp
  rw [C.normalLength_cast]
  exact C.periodic





end PeriodicMovieClip
end ContinuousRectangleTilings

end

/-! Assign exact absolute normal phases to the collector's scheduled slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}





theorem phaseResidue_readback (X : PeriodicMovieClip M movie) :
    ((X.phaseResidue.val : ℕ) : ℤ) = X.normalStart % (M : ℤ) := by
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')

theorem phaseGroup_eq_iff (X : PeriodicMovieClip M movie) (r : CollectorPhaseGroup M) :
    X.phaseGroup = r ↔ X.axis = movie.succAbove r.1 ∧ X.normalStart ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
  have hrLo : (0 : ℤ) ≤ r.2.val := Int.natCast_nonneg _
  have hrHi : (r.2.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr r.2.isLt
  have hMod : (r.2.val : ℤ) % (M : ℤ) = (r.2.val : ℤ) := Int.emod_eq_of_lt hrLo hrHi
  constructor
  · intro h
    have ha : X.normal = r.1 := congrArg Prod.fst h
    have hp : X.phaseResidue = r.2 := congrArg Prod.snd h
    refine ⟨congrArg movie.succAbove ha, ?_⟩
    change X.normalStart % (M : ℤ) = (r.2.val : ℤ) % (M : ℤ)
    rw [hMod, ← X.phaseResidue_readback, hp]
  · rintro ⟨ha, hp⟩
    apply Prod.ext
    · exact Fin.succAbove_right_injective ha
    · apply Fin.ext
      apply Int.ofNat_inj.mp
      change ((X.phaseResidue.val : ℕ) : ℤ) = (r.2.val : ℤ)
      rw [X.phaseResidue_readback]
      rw [← hMod]
      exact hp



end ContinuousRectangleTilings.PeriodicMovieClip

end

/-! Select the literal normal window for a collector slot. A terminal that
retains its original endpoint margins lies in the central slab, including
when it meets an outer wall in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}





theorem exists_of_room (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (pad : ℕ)
    (hRoom : 2 * ((pad : ℤ) + (M : ℤ)) < A.upper r.1 - A.lower r.1) :
    Nonempty (SelectedLiteralPhaseWindow A r pad) := by
  obtain ⟨lo, hi, n, hlo, hhi, hn, hLen, hStart, hFinish, hAtL, hAtU, hL, hU, fit⟩ :=
    exists_phaseTransportWindow M pad (r.2.val : ℤ) (A.lower r.1) (A.upper r.1) hRoom
  subst hi
  refine ⟨⟨lo, n, hlo, hhi, hn, hStart, hFinish, hAtL, hAtU, ?_, ?_, ?_⟩⟩
  · simpa only [Nat.cast_add] using hL
  · simpa only [Nat.cast_add] using hU
  · intro m t h X hGroup hWall
    have hSide := (X.phaseGroup_eq_iff r).mp hGroup
    have hAxis : X.normal = r.1 := Fin.succAbove_right_injective hSide.1
    have hStop : X.normalStart + (X.normalLength : ℤ) ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
      have hD : (M : ℤ) ∣ (X.normalLength : ℤ) := Int.natCast_dvd_natCast.mpr X.normalLength_dvd
      simpa only [add_zero] using hSide.2.add (Int.modEq_zero_iff_dvd.mpr hD)
    unfold PeriodicMovieClip.NormalWallMargins at hWall
    simp only [PeriodicMovieClip.axis, extrudedBox_transverse_lower, extrudedBox_transverse_upper, hAxis,
      Nat.cast_add] at hWall
    exact fit X.normalStart (X.normalStart + (X.normalLength : ℤ)) hSide.2 hStop hWall.1 hWall.2





end SelectedLiteralPhaseWindow
end ContinuousRectangleTilings

end

/-! Choose one count-late grid for every target phase, with exact divisibility
by the already selected target cell sizes. Ambient room implies every literal
phase window is long enough; no endpoint position is guessed. -/

set_option autoImplicit false
noncomputable section
namespace ContinuousRectangleTilings
open scoped BigOperators





theorem SelectedLiteralPhaseWindow.length_ge_of_ambient
    {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
    (W : SelectedLiteralPhaseWindow A r pad) (length : ℤ)
    (hRoom : 2 * ((pad : ℤ) + (M : ℤ)) + length ≤ A.upper r.1 - A.lower r.1) :
    length ≤ W.finish - W.start := by
  have hl := W.lowerDepth
  have hu := W.upperDepth
  push_cast at hl hu
  change A.upper r.1 - W.finish < (pad : ℤ) + (M : ℤ) at hu
  omega

end ContinuousRectangleTilings

end

/-! The actual continuing collector lanes, indexed by their original
left/right source keys. No packet heights or normal endpoints are
replaced when the raw finite family is passed to periodic padding. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {ι κ : Type}





theorem continuingLaneIndex_subset (J : Finset ι) (receive : ι → ℕ)
    (K : Finset κ) (emit : κ → ℕ) (k : ℕ) :
    continuingLaneIndex J receive K emit k ⊆ J.disjSum K := by
  rintro (p | q) hp
  · exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
  · exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1











end ContinuousRectangleTilings.StraightMovieBridge

end

/-! An active terminal is not one of the continuing lanes in the same
literal collector phase. Thus true global source separation gives the
required raw-to-active-terminal guard without any self-separation premise. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped Classical

theorem actualCollector_active_not_continuing {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M)
    (p : ι ⊕ κ) (hActive : (actualCollectorTerminal X Y p).phaseGroup = r) :
    p ∉ actualCollectorContinuingIndex J X K Y r := by
  intro h
  cases p with
  | inl p =>
    have hp := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp h)).2
    change (collectorPhaseIndex M r).val < (collectorPhaseIndex M (X p).incoming.phaseGroup).val at hp
    change (X p).incoming.phaseGroup = r at hActive
    rw [hActive] at hp
    omega
  | inr p =>
    have hp := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp h)).2
    change (collectorPhaseIndex M (Y p).outgoing.phaseGroup).val < (collectorPhaseIndex M r).val at hp
    change (Y p).outgoing.phaseGroup = r at hActive
    rw [hActive] at hp
    omega



theorem actualCollector_raw_active_guard {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M) (guard : ℤ)
    (hGuard : (J.disjSum K : Set (ι ⊕ κ)).Pairwise fun p q =>
      (continuingLaneClip X Y p).footprint.SeparatedBy (continuingLaneClip X Y q).footprint guard) :
    ∀ p ∈ actualCollectorContinuingIndex J X K Y r,
      ∀ q ∈ (J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r),
        (continuingLaneClip X Y p).footprint.SeparatedBy (actualCollectorTerminal X Y q).footprint guard := by
  intro p hp q hq
  have hpAll := continuingLaneIndex_subset J (actualCollectorReceive X) K (actualCollectorEmit Y)
    (collectorPhaseIndex M r).val hp
  have hqAll := (Finset.mem_filter.mp hq).1
  have hne : p ≠ q := by
    intro he
    subst q
    exact actualCollector_active_not_continuing J X K Y r p (Finset.mem_filter.mp hq).2 hp
  have h := hGuard hpAll hqAll hne
  cases q <;> exact h

theorem actualCollector_raw_registry_guard {ι κ υ : Type} [Fintype υ] {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M)
    (boxes : υ → HalfOpenLatticeBox 3) (guard : ℤ)
    (hGuard : (J.disjSum K : Set (ι ⊕ κ)).Pairwise fun p q =>
      (continuingLaneClip X Y p).footprint.SeparatedBy (continuingLaneClip X Y q).footprint guard)
    (hPhysical : ∀ p ∈ actualCollectorContinuingIndex J X K Y r, ∀ i,
      (continuingLaneClip X Y p).footprint.SeparatedBy (boxes i) guard) :
    ∀ p ∈ actualCollectorContinuingIndex J X K Y r,
      ∀ q ∈ (Finset.univ : Finset υ).disjSum
        ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)),
      (continuingLaneClip X Y p).footprint.SeparatedBy
        (Sum.elim boxes (fun b => (actualCollectorTerminal X Y b).footprint) q) guard := by
  intro p hp q hq
  cases q with
  | inl i => exact hPhysical p hp i
  | inr q => exact actualCollector_raw_active_guard J X K Y r guard hGuard p hp q (Finset.inr_mem_disjSum.mp hq)

end ContinuousRectangleTilings

end

/-! Exact movie-time bounds of the original forward and backward terminals
in their actual collector phase. No common terminal height is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped Classical

theorem actualCollector_active_terminal_times {ι κ : Type} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M)
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (hLeft : ∀ p ∈ J, (X p).arrival = (C.cell (actualCollectorReceive X p)).lower ∧
      (X p).arrivalWidth ≤ (C.cell (actualCollectorReceive X p)).width)
    (hRight : ∀ p ∈ K, (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper ∧
      (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width)
    (r : CollectorPhaseGroup M) :
    ∀ p ∈ (J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r),
      let cell := C.cell (collectorPhaseIndex M r).val
      cell.lower ≤ (actualCollectorTerminal X Y p).start ∧
      (actualCollectorTerminal X Y p).start + ((actualCollectorTerminal X Y p).width : ℤ) ≤
        cell.lower + (cell.width : ℤ) ∧
      (if actualCollectorUpper p then
        (actualCollectorTerminal X Y p).start + ((actualCollectorTerminal X Y p).width : ℤ) =
          cell.lower + (cell.width : ℤ)
       else (actualCollectorTerminal X Y p).start = cell.lower) := by
  intro p hp cell
  obtain ⟨hp, hPhase⟩ := Finset.mem_filter.mp hp
  have hCell := cell.width_cast
  cases p with
  | inl p =>
    change (X p).incoming.phaseGroup = r at hPhase
    have hIndex : actualCollectorReceive X p = (collectorPhaseIndex M r).val := by
      unfold actualCollectorReceive
      rw [hPhase]
    obtain ⟨hFace, hWidth⟩ := hLeft p (Finset.inl_mem_disjSum.mp hp)
    rw [hIndex] at hFace hWidth
    change (X p).arrival = cell.lower at hFace
    change (X p).arrivalWidth ≤ cell.width at hWidth
    change cell.lower ≤ (X p).arrival ∧ (X p).arrival + ((X p).arrivalWidth : ℤ) ≤
      cell.lower + (cell.width : ℤ) ∧ (X p).arrival = cell.lower
    have hw := Int.ofNat_le.mpr hWidth
    exact ⟨hFace.ge, by omega, hFace⟩
  | inr p =>
    change (Y p).outgoing.phaseGroup = r at hPhase
    have hIndex : actualCollectorEmit Y p = (collectorPhaseIndex M r).val := by
      unfold actualCollectorEmit
      rw [hPhase]
    obtain ⟨hFace, hWidth⟩ := hRight p (Finset.inr_mem_disjSum.mp hp)
    rw [hIndex] at hFace hWidth
    change (Y p).outgoing.width ≤ cell.width at hWidth
    change cell.lower ≤ (Y p).outgoing.start ∧
      (Y p).outgoing.start + ((Y p).outgoing.width : ℤ) ≤ cell.lower + (cell.width : ℤ) ∧
      (Y p).outgoing.start + ((Y p).outgoing.width : ℤ) = cell.lower + (cell.width : ℤ)
    change (Y p).outgoing.start + ((Y p).outgoing.width : ℤ) = cell.upper at hFace
    have hw := Int.ofNat_le.mpr hWidth
    exact ⟨by omega, by omega, by omega⟩

end ContinuousRectangleTilings

end

/-! Read actual collector windows, chronology cells, source periods and
finite source counts into the uniform numerical middle budget. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {cutoff oldBound pad physicalBound rawBound physicalCount sourceCount spineMinimum capMinimum : ℕ}
  {cellSize meshSize oldClear : Fin 3 → ℕ}

theorem MiddleCollectorNumerics.exists_actualWindow
    (N : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount spineMinimum capMinimum cellSize meshSize oldClear)
    (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M)
    (hAmbient : ∀ j, (N.ambientMinimum : ℤ) ≤ A.upper j - A.lower j) :
    ∃ window : SelectedLiteralPhaseWindow A r pad,
      N.normalSize ≤ window.finish - window.start ∧
      2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start := by
  obtain ⟨window⟩ := SelectedLiteralPhaseWindow.exists_of_room A r pad (N.cap_room.trans_le (hAmbient r.1))
  exact ⟨window, window.length_ge_of_ambient _ (N.normal_room.trans (hAmbient r.1)),
    window.length_ge_of_ambient _ (N.entering_room.trans (hAmbient r.1))⟩

theorem MiddleCollectorNumerics.actual_geometry_thresholds
    (N : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount spineMinimum capMinimum cellSize meshSize oldClear)
    (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (height : ℕ)
    (hAmbient : ∀ j, (N.ambientMinimum : ℤ) ≤ A.upper j - A.lower j)
    (hMovie : N.movieMinimum ≤ height) :
    ((2 * meshSize r.1 + 6 * cellSize r.1 + 1 : ℕ) : ℤ) ≤ height ∧
    (∀ j ≠ r.1, ((5 * meshSize r.1 + 8 * cellSize r.1 : ℕ) : ℤ) ≤ A.upper j - A.lower j) ∧
    (∀ j ≠ r.1, (N.fine : ℤ) ≤ A.upper j - A.lower j) ∧
    (∀ j ≠ r.1, N.width ≤ A.upper j - A.lower j) ∧
    (∀ j, A.lower j ≤ A.upper j) := by
  refine ⟨Int.ofNat_le.mpr ((N.movie_height r.1).trans hMovie), ?_, ?_, ?_, ?_⟩
  · intro j _
    exact (Int.ofNat_le.mpr (N.lateral r.1)).trans (hAmbient j)
  · intro j _
    exact (Int.ofNat_le.mpr N.fine_room).trans (hAmbient j)
  · intro j _
    exact N.transverse_room.trans (hAmbient j)
  · intro j
    have h := hAmbient j
    have hp := Int.natCast_nonneg N.ambientMinimum
    omega



theorem PeriodicMovieClip.normal_width_ge_period (X : PeriodicMovieClip M movie)
    (hPositive : X.footprint.lower X.normal < X.footprint.upper X.normal) :
    (M : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal := by
  have hLen := X.normalLength_cast
  have hPos : 0 < X.normalLength := by
    change (X.normalLength : ℤ) = X.footprint.upper X.normal - X.footprint.lower X.normal at hLen
    omega
  have h := Int.ofNat_le.mpr (Nat.le_of_dvd hPos X.normalLength_dvd)
  simpa only [X.normalLength_cast, PeriodicMovieClip.normalStart] using h

theorem PeriodicMovieClip.normal_width_ge_early_cutoff (X : PeriodicMovieClip M movie)
    (hCutoff : cutoff ≤ (M : ℕ))
    (hPositive : X.footprint.lower X.normal < X.footprint.upper X.normal) :
    (cutoff : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal :=
  (Int.ofNat_le.mpr hCutoff).trans (X.normal_width_ge_period hPositive)



end ContinuousRectangleTilings

end

/-! Instantiate every middle seed from true common source positions and
the original chronology. Numerical fields, active source masks, terminal
time/face bounds, period minima and registry guards are derived here. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped Classical

theorem MiddleCollectorNumerics.exists_seed_of_positions_p2mProof_81e7135e0949
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {cutoff oldBound pad physicalBound rawBound physicalCount sourceCount spineMinimum capMinimum : ℕ}
    {cellSize meshSize oldClear : Fin 3 → ℕ}
    (N : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount spineMinimum capMinimum cellSize meshSize oldClear)
    (hCutM : cutoff ≤ (M : ℕ)) (hPad : capMinimum ≤ pad) (hCell : ∀ axis, 0 < cellSize axis)
    {ι κ υ : Type} [Fintype υ] {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (hCount : C.count = 3 * (M : ℕ))
    (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (boxes : υ → HalfOpenLatticeBox 3)
    (minimum : ℕ)
    (hAmbient : ∀ j, (N.ambientMinimum : ℤ) ≤ A.upper j - A.lower j)
    (hClock : ∀ k < C.count, N.movieMinimum ≤ (C.cell k).width)
    (hLeft : ∀ p ∈ J, (X p).arrival = (C.cell (actualCollectorReceive X p)).lower ∧
      (X p).arrivalWidth ≤ (C.cell (actualCollectorReceive X p)).width)
    (hRight : ∀ p ∈ K, (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper ∧
      (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (X p).arrivalWidth ∧ (X p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ K, minimum ≤ (Y p).outgoing.width ∧ (Y p).outgoing.width ≤ oldBound)
    (hPhysicalCount : Fintype.card υ ≤ physicalCount) (hSources : J.card + K.card ≤ sourceCount)
    (hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (hBoxWall : ∀ i j,
      ((boxes i).lower j = A.lower j ∨ (N.sourceGuard : ℤ) ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ (N.sourceGuard : ℤ) ≤ A.upper j - (boxes i).upper j))
    (hBoxPair : Pairwise fun i j => (boxes i).SeparatedBy (boxes j) (N.sourceGuard : ℤ))
    (hNest : ∀ p ∈ J.disjSum K, (continuingLaneClip X Y p).footprint.IsNestedIn A)
    (hNormalPositive : ∀ p ∈ J.disjSum K,
      (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal <
        (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal)
    (hShort : ∀ p ∈ J.disjSum K, ∀ j ≠ (continuingLaneClip X Y p).normal,
      ((max cutoff minimum : ℕ) : ℤ) ≤ (continuingLaneClip X Y p).footprint.upper j -
        (continuingLaneClip X Y p).footprint.lower j ∧
      (continuingLaneClip X Y p).footprint.upper j - (continuingLaneClip X Y p).footprint.lower j ≤
        ((min rawBound oldBound : ℕ) : ℤ))
    (hShortWall : ∀ p ∈ J.disjSum K, ∀ j ≠ (continuingLaneClip X Y p).normal,
      (N.sourceGuard : ℤ) ≤ (continuingLaneClip X Y p).footprint.lower j - A.lower j ∧
      (N.sourceGuard : ℤ) ≤ A.upper j - (continuingLaneClip X Y p).footprint.upper j)
    (hOwnWall : ∀ p ∈ J.disjSum K,
      ((continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal = A.lower (continuingLaneClip X Y p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal - A.lower (continuingLaneClip X Y p).normal) ∧
      ((continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal = A.upper (continuingLaneClip X Y p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          A.upper (continuingLaneClip X Y p).normal - (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal))
    (hFar : ∀ p ∈ J.disjSum K,
      (N.sourceGuard : ℤ) ≤ (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal - A.lower (continuingLaneClip X Y p).normal ∨
      (N.sourceGuard : ℤ) ≤ A.upper (continuingLaneClip X Y p).normal - (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal)
    (hPair : (J.disjSum K : Set (ι ⊕ κ)).Pairwise fun p q =>
      (continuingLaneClip X Y p).footprint.SeparatedBy (continuingLaneClip X Y q).footprint (N.sourceGuard : ℤ))
    (hSourceBox : ∀ p ∈ J.disjSum K, ∀ i,
      (continuingLaneClip X Y p).footprint.SeparatedBy (boxes i) (N.sourceGuard : ℤ))
    (hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (r : CollectorPhaseGroup M) :
    Nonempty (ActiveCollectorPhaseSeed cutoff P M movie A physical J X K Y r
      (C.cell (collectorPhaseIndex M r).val).lower (C.cell (collectorPhaseIndex M r).val).width
      minimum (middleCollectorNativeCount physicalCount) (2 * sourceCount) oldBound (oldClear r.1)
      (cellSize r.1) (meshSize r.1)) := by
  let all := J.disjSum K
  let src := continuingLaneClip X Y
  let term := actualCollectorTerminal X Y
  let active := all.filter (fun p => (term p).phaseGroup = r)
  let idx := actualCollectorContinuingIndex J X K Y r
  let cell := C.cell (collectorPhaseIndex M r).val
  have hFoot (p : ι ⊕ κ) : (term p).footprint = (src p).footprint := by cases p <;> rfl
  have hNorm (p : ι ⊕ κ) : (term p).normal = (src p).normal := by cases p <;> rfl
  have hIdx (p : ι ⊕ κ) (hp : p ∈ idx) : p ∈ all :=
    continuingLaneIndex_subset J (actualCollectorReceive X) K (actualCollectorEmit Y) _ hp
  have hActive (p : ι ⊕ κ) (hp : p ∈ active) : p ∈ all := (Finset.mem_filter.mp hp).1
  have hk : (collectorPhaseIndex M r).val < C.count := hCount.symm ▸ (collectorPhaseIndex M r).isLt
  obtain ⟨window, hNormalRoom, hEntering⟩ := N.exists_actualWindow A r hAmbient
  obtain ⟨hTime, hLateral, hSpan, hTransverse, hOrder⟩ :=
    N.actual_geometry_thresholds A r cell.width hAmbient (hClock _ hk)
  have hTimes := actualCollector_active_terminal_times C J X K Y hLeft hRight r
  have hOldGap : oldClear r.1 ≤ N.sourceGuard := by
    have h := N.gap r.1
    have hs := N.source_short_wall
    omega
  have hClipSpine : 3 * (N.fine : ℕ) + N.earlyGap ≤ N.sourceGuard := by
    have h := N.source_short_wall
    omega
  have hTermMargins (p : ι ⊕ κ) (hp : p ∈ all) :
      (term p).NormalWallMargins (extrudedBox movie cell.lower cell.width A) (pad + (M : ℕ)) := by
    unfold PeriodicMovieClip.NormalWallMargins
    rw [(term p).normalLength_cast]
    simp only [PeriodicMovieClip.normalStart, PeriodicMovieClip.axis, add_sub_cancel,
      extrudedBox_transverse_lower, extrudedBox_transverse_upper, hFoot, hNorm]
    have hb := Int.ofNat_le.mpr (le_max_right cutoff (pad + (M : ℕ)))
    exact ⟨((hOwnWall p hp).1).imp_right (hb.trans ·), ((hOwnWall p hp).2).imp_right (hb.trans ·)⟩
  have hClip (p : ι ⊕ κ) (hp : p ∈ active) := hTimes p hp
  have hRegistry : ∀ p ∈ idx, ∀ q ∈ Finset.univ.disjSum active,
      (src p).footprint.SeparatedBy (Sum.elim boxes (fun p => (term p).footprint) q)
        ((N.registeredGap + N.loss : ℕ) : ℤ) := by
    apply actualCollector_raw_registry_guard J X K Y r boxes ((N.registeredGap + N.loss : ℕ) : ℤ)
    · intro p hp q hq hne
      exact (hPair hp hq hne).lower_gap (Int.ofNat_le.mpr N.source_registry)
    · intro p hp i
      exact (hSourceBox p (hIdx p hp) i).lower_gap (Int.ofNat_le.mpr N.source_registry)
  refine ⟨{
    physicalKey := υ
    finite := inferInstance
    boxes := boxes
    pad := pad
    window := window
    fine := N.fine
    registeredGap := N.registeredGap
    loss := N.loss
    bound := rawBound
    earlyGap := N.earlyGap
    spineMinimum := spineMinimum
    capMinimum := capMinimum
    physicalBound := physicalBound
    spineNativeCount := physicalCount
    spineForeignCount := 2 * sourceCount
    guard := N.guard
    width := N.width
    normalSize := N.normalSize
    hC := hCell r.1
    hFine := N.fine.pos
    hDiv := (N.fine_cell r.1).1
    hTime := hTime
    hLateral := hLateral
    hOrder := hOrder
    solve := N.solve r.1
    hSourceCount := hPhysicalCount
    hForeignCount := Nat.mul_le_mul_left 2 hSources
    hNativeCount := le_rfl
    hCarrierCount := Nat.mul_le_mul_left 2 hSources
    hPad := hPad
    hGap := N.gap r.1
    hRegisteredGuard := N.registered_guard
    hRegisteredClip := by exact_mod_cast N.registered_clip r.1
    hRegisteredZero := Int.natCast_nonneg _
    hNormal := hNormalRoom
    hTransverse := hTransverse
    hBoxNest := hBoxNest
    hBoxSize := hBoxSize
    hBoxWalls := fun i j => ⟨((hBoxWall i j).1).imp_right (N.source_physical.trans ·),
      ((hBoxWall i j).2).imp_right (N.source_physical.trans ·)⟩
    hBoxPair := fun _ _ hne => (hBoxPair hne).lower_gap N.source_physical
    hBoxClip := ?_
    hClip := ?_
    hClipWalls := fun p hp => hTermMargins p (hActive p hp)
    hClipSpineWalls := ?_
    hClipPair := ?_
    hPhysicalSub := hPhysicalSub
    hPatch := hPatch
    hLoss := by simpa only [middleCollectorLoss] using N.loss_eq
    hPeriod := C.cell_width_dvd hk
    hFineM := N.fine_period
    hFloor := (N.fine_cell r.1).2
    hSpan := hSpan
    hWindow := hEntering
    hRawNest := fun p hp => hNest p (hIdx p hp)
    hRawWidth := ?_
    hRawShort := fun p hp j hj => ((hShort p (hIdx p hp) j hj).2).trans (Int.ofNat_le.mpr (min_le_left _ _))
    hOwnWall := ?_
    hFarOwn := fun p hp _ => (hFar p (hIdx p hp)).imp
      ((Int.ofNat_le.mpr N.source_far).trans ·) ((Int.ofNat_le.mpr N.source_far).trans ·)
    hRawShortWalls := fun p hp j hj => ⟨(Int.ofNat_le.mpr N.source_short_wall).trans (hShortWall p (hIdx p hp) j hj).1,
      (Int.ofNat_le.mpr N.source_short_wall).trans (hShortWall p (hIdx p hp) j hj).2⟩
    hRawPair := fun p hp q hq hne => (hPair (hIdx p hp) (hIdx q hq) hne).lower_gap (Int.ofNat_le.mpr (N.source_pair r.1))
    hRawRegistry := hRegistry }⟩
  · intro i p hp
    rw [hFoot]
    exact (hSourceBox p (hActive p hp) i).symm.lower_gap N.source_physical
  · intro p hp
    have ha := hActive p hp
    have ht := hClip p hp
    have hw : minimum ≤ (term p).width ∧ (term p).width ≤ oldBound := by
      cases p with
      | inl p => exact hLeftWidth p (Finset.inl_mem_disjSum.mp ha)
      | inr p => exact hRightWidth p (Finset.inr_mem_disjSum.mp ha)
    refine ⟨by rw [hFoot]; exact hNest p ha, ⟨ht.1, ht.2.1⟩, ht.2.2, hw, ?_, ?_⟩
    · intro j hj
      rw [hNorm] at hj
      rw [hFoot]
      exact ⟨(Int.ofNat_le.mpr (le_max_right _ _)).trans (hShort p ha j hj).1,
        (hShort p ha j hj).2.trans (Int.ofNat_le.mpr (min_le_right _ _))⟩
    · intro j hj
      rw [hNorm] at hj
      rw [hFoot]
      have h := hShortWall p ha j hj
      have hg := Int.ofNat_le.mpr hOldGap
      dsimp only [src]
      exact ⟨by omega, by omega⟩
  · intro p hp j hj
    rw [hNorm] at hj
    rw [hFoot]
    have h := hShortWall p (hActive p hp) j hj
    have hg := Int.ofNat_le.mpr hClipSpine
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hg
    dsimp only [src]
    exact ⟨by omega, by omega⟩
  · intro p hp q hq hne _
    rw [hFoot, hFoot]
    apply (hPair (hActive p hp) (hActive q hq) hne).lower_gap
    exact_mod_cast N.source_same_face r.1
  · intro p hp j
    by_cases hj : j = (src p).normal
    · subst j
      exact (src p).normal_width_ge_early_cutoff hCutM (hNormalPositive p (hIdx p hp))
    · exact (Int.ofNat_le.mpr (le_max_left _ _)).trans (hShort p (hIdx p hp) j hj).1
  · intro p hp
    have hb := Int.ofNat_le.mpr (le_max_left cutoff (pad + (M : ℕ)))
    exact ⟨((hOwnWall p (hIdx p hp)).1).imp_right (hb.trans ·),
      ((hOwnWall p (hIdx p hp)).2).imp_right (hb.trans ·)⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.MiddleCollectorNumerics.exists_seed_of_positions_p2mProof_81e7135e0949 := @ContinuousRectangleTilings.MiddleCollectorNumerics.exists_seed_of_positions_p2mProof_81e7135e0949
