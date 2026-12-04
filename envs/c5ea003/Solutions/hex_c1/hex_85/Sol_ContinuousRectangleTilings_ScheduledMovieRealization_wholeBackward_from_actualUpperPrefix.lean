-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.wholeBackward_from_actualUpperPrefix
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:45:24.425801+00:00
-- url     : https://prove2.me/submissions/69931c7a-db31-4b5e-8f6f-241082cf74c2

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_38.hex_7d.Def_RectangleTilingsCausalOutsideCollectorRetiming
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection

/-! Compose a finite chronological movie with literal array boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary

theorem shiftHeight_zero (A : ArrayBoundary P movie scale) : A.shiftHeight 0 = A := by
  cases A
  simp [shiftHeight]

theorem PhaseMatched.shiftHeight_left {M H : ℕ} {A B : ArrayBoundary P movie scale}
    (h : PhaseMatched M A B) (hH : M ∣ H) : PhaseMatched M (A.shiftHeight H) B := by
  refine ⟨h.1, fun p hp => ?_⟩
  have h0 : Nat.ModEq M H 0 := (Nat.modEq_zero_iff_dvd).mpr hH
  simpa only [ArrayBoundary.shiftHeight, zero_add] using h0.add (h.2 p hp)

end ArrayBoundary

namespace PositiveArrayStage

/-- Each internal join is filled by the literal original arrays. The
external boundary and each stage's actual reserve are retained. -/
theorem concat_periodic (M : ℕ) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M)
    (cuts : ℕ → ℤ) (height : ℕ → ℕ)
    (input output : ℕ → ArrayBoundary P movie scale) (keep : ℕ → Finset (Site 4))
    (n : ℕ)
    (hStage : ∀ k ≤ n, PositiveArrayStage base (input k) (output k) (keep k) (cuts k) (height k))
    (hPeriod : ∀ k ≤ n, M ∣ height k)
    (hCuts : ∀ k < n, cuts (k + 1) = cuts k + (height k : ℤ))
    (hPhase : ∀ k < n, ArrayBoundary.PhaseMatched M (output k) (input (k + 1))) :
    let elapsed := (Finset.range n).sum height
    let total := (Finset.range (n + 1)).sum height
    let reserved := (Finset.range (n + 1)).biUnion keep
    cuts n = cuts 0 + (elapsed : ℤ) ∧
      PositiveArrayStage base (input 0) ((output n).shiftHeight elapsed) reserved (cuts 0) total := by
  classical
  induction n with
  | zero =>
    simpa [ArrayBoundary.shiftHeight_zero] using And.intro (rfl : cuts 0 = cuts 0) (hStage 0 le_rfl)
  | succ n ih =>
    obtain ⟨hc, hInitial⟩ := ih (fun k hk => hStage k (hk.trans (Nat.le_succ _)))
      (fun k hk => hPeriod k (hk.trans (Nat.le_succ _)))
      (fun k hk => hCuts k (hk.trans (Nat.lt_succ_self _)))
      (fun k hk => hPhase k (hk.trans (Nat.lt_succ_self _)))
    let H := (Finset.range (n + 1)).sum height
    have hEnd : cuts (n + 1) = cuts 0 + (H : ℤ) := by
      change cuts n = cuts 0 + (((Finset.range n).sum height : ℕ) : ℤ) at hc
      rw [hCuts n (Nat.lt_succ_self n), hc]
      simp only [H, Finset.sum_range_succ, Nat.cast_add, add_assoc]
    have hH : M ∣ H := by
      apply Finset.dvd_sum
      intro k hk
      exact hPeriod k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (Nat.le_succ n))
    have hPrev : M ∣ (Finset.range n).sum height := by
      apply Finset.dvd_sum
      intro k hk
      exact hPeriod k ((Nat.le_of_lt (Finset.mem_range.mp hk)).trans (Nat.le_succ n))
    have hNext := hStage (n + 1) le_rfl
    rw [hEnd] at hNext
    have hJoined := hInitial.append hNext hM hH ((hPhase n (Nat.lt_succ_self n)).shiftHeight_left hPrev)
    refine ⟨hEnd, ?_⟩
    have hKeep : (Finset.range (n + 1 + 1)).biUnion keep =
        (Finset.range (n + 1)).biUnion keep ∪ keep (n + 1) := by
      rw [Finset.range_add_one, Finset.biUnion_insert]
      exact Finset.union_comm _ _
    simpa only [hKeep, Finset.sum_range_succ, H] using hJoined



end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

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











theorem cell_next {k : ℕ} (hk : k + 1 < C.count) : (C.cell k).upper = (C.cell (k + 1)).lower := by
  rw [C.cell_upper (by omega), C.cell_lower hk]









theorem exists_cell {z : ℤ} (hz : start ≤ z) (hz' : z < finish) :
    ∃ k < C.count, (C.cell k).lower ≤ z ∧ z < (C.cell k).upper := by
  have h : ∀ n ≤ C.count, z < C.cut n → ∃ k < n, C.cut k ≤ z ∧ z < C.cut (k + 1) := by
    intro n
    induction n with
    | zero => intro _ hn; rw [C.origin] at hn; omega
    | succ n ih =>
      intro hn hnz
      by_cases hprev : z < C.cut n
      · obtain ⟨k, hk, hl, hu⟩ := ih (by omega) hprev
        exact ⟨k, by omega, hl, hu⟩
      · exact ⟨n, by omega, by omega, hnz⟩
  obtain ⟨k, hk, hl, hu⟩ := h C.count le_rfl (by simpa only [C.final] using hz')
  exact ⟨k, hk, by simpa only [C.cell_lower hk, C.cell_upper hk] using And.intro hl hu⟩

/-- Literal cell slabs cover the whole middle, including a zero-length
middle with no cells. -/
theorem slab_biUnion (movie : Fin 4) (base : Finset (Site 3)) :
    (Finset.range C.count).biUnion (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base) =
      extrudedRegion movie start ((Finset.range C.count).sum (fun k => (C.cell k).width)) base := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_extrudedRegion]
  constructor
  · rintro ⟨k, hk, hl, hu, hb⟩
    have hw := (C.cell k).width_cast
    have hB := C.cell_bounds hk
    have ht := C.total_width
    exact ⟨by omega, by omega, hb⟩
  · rintro ⟨hl, hu, hb⟩
    have ht := C.total_width
    obtain ⟨k, hk, hkl, hku⟩ := C.exists_cell hl (by omega)
    refine ⟨k, hk, hkl, ?_, hb⟩
    have hw := (C.cell k).width_cast
    omega

/-- Clipping each physical reserve to each stage gives precisely its
original restriction to the whole middle slab. -/
theorem physicalReserve_biUnion (movie : Fin 4) (base : Finset (Site 3))
    (physical : Finset (Site 4)) :
    (Finset.range C.count).biUnion (fun k => physical ∩
      extrudedRegion movie (C.cell k).lower (C.cell k).width base) =
      physical ∩ extrudedRegion movie start ((Finset.range C.count).sum (fun k => (C.cell k).width)) base := by
  rw [← C.slab_biUnion movie base]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  aesop

end LiteralMovieChronology







end ContinuousRectangleTilings

end

/-! The exact two outside stages determine the central array charge
comparison even while the complete run reserves are still omitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)









theorem rightHeight_end : S.outsideStart + (S.rightHeight : ℤ) = A.upper movie := by
  have h := S.time.within.2
  unfold outsideStart rightHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega







end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Exact footprints inside the slabs traversed by a positive movie bridge. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}



/-- Every fully traversed stage sees the exact same stationary footprint. -/
theorem through_readback (X : StraightMovieBridge M movie) (start : ℤ) (height : ℕ)
    (hLo : X.cut ≤ start) (hHi : start + (height : ℤ) ≤ X.arrival) :
    X.cells.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) =
      extrudedRegion movie start height X.outgoing.footprint.finsetCells := by
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨_, _, hSpace⟩, hlo, hhi⟩
    exact ⟨hlo, hhi, hSpace⟩
  · rintro ⟨hlo, hhi, hSpace⟩
    refine ⟨⟨?_, ?_, hSpace⟩, hlo, hhi⟩
    · unfold cut at hLo
      omega
    · omega









end ContinuousRectangleTilings.StraightMovieBridge

end

/-! The exact reserve of the online movie is read from the original
and parked bridges. A prior batch contributes its complete stationary
columns, and the current batch contributes its literal local reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {ι : Type} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

theorem filter_time_empty_before (X : StraightMovieBridge M movie) (lo hi : ℤ)
    (h : hi ≤ X.outgoing.start) :
    X.cells.filter (fun u => lo ≤ u movie ∧ u movie < hi) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hx, _, ht⟩ := Finset.mem_filter.mp hu
  exact (not_lt_of_ge (h.trans ((X.movieCells_mem u).mp hx).1)) ht

theorem filter_time_empty_after (X : StraightMovieBridge M movie) (lo hi : ℤ)
    (h : X.arrival + (X.arrivalWidth : ℤ) ≤ lo) :
    X.cells.filter (fun u => lo ≤ u movie ∧ u movie < hi) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hx, ht, _⟩ := Finset.mem_filter.mp hu
  exact (not_lt_of_ge (h.trans ht)) ((X.movieCells_mem u).mp hx).2.1

variable (C : LiteralMovieChronology start finish M)

private theorem separated_cells {i j : ℕ} (hij : i < j) (hj : j < C.count) :
    (C.cell i).upper ≤ (C.cell j).lower := by
  rw [C.cell_upper (hij.trans hj), C.cell_lower hj]
  exact C.cut_mono hij hj.le

theorem online_parkedChain_cell_readback
    (I : Finset ι) (born : ι → Fin C.count) (X Y : ι → StraightMovieBridge M movie)
    (hInput : ∀ p ∈ I,
      (C.cell (born p).val).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ (C.cell (born p).val).upper)
    (hPark : ∀ p ∈ I,
      (C.cell (born p).val).lower ≤ (Y p).outgoing.start ∧
      (Y p).cut ≤ (C.cell (born p).val).upper ∧ finish ≤ (Y p).arrival)
    (k : ℕ) (hk : k < C.count) :
    let W := C.cell k
    let across := fun u : Site 4 => W.lower ≤ u movie ∧ u movie < W.upper
    let prior := I.filter fun p => (born p).val < k
    let current := I.filter fun p => (born p).val = k
    ((I.biUnion fun p => (X p).cells ∪ (Y p).cells).filter across) =
      extrudedRegion movie W.lower W.width (prior.biUnion fun p => (Y p).outgoing.footprint.finsetCells) ∪
        current.biUnion (fun p => ((X p).cells ∪ (Y p).cells).filter across) := by
  intro W across prior current
  have hEnd : W.lower + (W.width : ℤ) = W.upper := by
    have h := W.width_cast
    omega
  have oldRead (p : ι) (hp : p ∈ I) (h : (born p).val < k) :
      ((X p).cells ∪ (Y p).cells).filter across =
        extrudedRegion movie W.lower W.width (Y p).outgoing.footprint.finsetCells := by
    have hSep : (C.cell (born p).val).upper ≤ W.lower := separated_cells C h hk
    have hX := (X p).filter_time_empty_after W.lower W.upper ((hInput p hp).2.trans hSep)
    have hY := (Y p).through_readback W.lower W.width ((hPark p hp).2.1.trans hSep)
      (hEnd.symm ▸ (C.cell_bounds hk).2.trans (hPark p hp).2.2)
    rw [hEnd] at hY
    exact (Finset.filter_union _ _ _).trans (by rw [hX, Finset.empty_union, hY])
  have laterRead (p : ι) (hp : p ∈ I) (h : k < (born p).val) :
      ((X p).cells ∪ (Y p).cells).filter across = ∅ := by
    have hSep : W.upper ≤ (C.cell (born p).val).lower :=
      separated_cells C h (born p).isLt
    have hX := (X p).filter_time_empty_before W.lower W.upper (hSep.trans (hInput p hp).1)
    have hY := (Y p).filter_time_empty_before W.lower W.upper (hSep.trans (hPark p hp).1)
    exact (Finset.filter_union _ _ _).trans (by rw [hX, hY, Finset.empty_union])
  rw [Finset.filter_biUnion, extrudedRegion_biUnion]
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion, prior, current, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hCell, hAcross⟩
    have hAll : u ∈ ((X p).cells ∪ (Y p).cells).filter across :=
      Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hCell, hAcross⟩
    rcases lt_trichotomy (born p).val k with h | h | h
    · rw [oldRead p hp h] at hAll
      exact Or.inl ⟨p, ⟨hp, h⟩, hAll⟩
    · exact Or.inr ⟨p, ⟨hp, h⟩, ⟨hCell, hAcross⟩⟩
    · rw [laterRead p hp h] at hAll
      exact (Finset.notMem_empty u hAll).elim
  · rintro (⟨p, ⟨hp, h⟩, hu⟩ | ⟨p, ⟨hp, _⟩, hu, htime⟩)
    · have hAll : u ∈ ((X p).cells ∪ (Y p).cells).filter across := by
        rw [oldRead p hp h]
        exact hu
      obtain ⟨hCell, htime⟩ := Finset.mem_filter.mp hAll
      exact ⟨p, hp, Finset.mem_union.mp hCell, htime⟩
    · exact ⟨p, hp, hu, htime⟩

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! Chronological assembly of literal batches chosen during construction.
Previous batches occupy only their parked columns and later batches do
not enter the present slab. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical BigOperators

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  (C : LiteralMovieChronology start finish M)



namespace OutsideCellBatch

variable {C} {base : Finset (Site 3)}



variable (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)























theorem fullWorld_cell (physical : Finset (Site 4)) (k : ℕ) (hk : k < C.count) :
    fullWorld D physical ∩ slit (base := base) (C := C) (movie := movie) k =
      localWorld D physical k ∩ slit (base := base) (C := C) (movie := movie) k := by
  classical
  let W := C.cell k
  let across := fun u : Site 4 => W.lower ≤ u movie ∧ u movie < W.upper
  let all := (Finset.univ : Finset (Key D)).biUnion
    (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)
  have hFilter : all.filter across =
      extrudedRegion movie W.lower W.width (priorFootprint D k) ∪ (bornRegion D k).filter across := by
    have hRead := StraightMovieBridge.online_parkedChain_cell_readback C Finset.univ
      (fun p : Key D => p.1) (originalAt D) (parkedAt D)
      (fun p _ => ⟨(D p.1).original_start p.2, (D p.1).original_end p.2⟩)
      (fun p _ => ⟨(D p.1).parked_start p.2, (D p.1).parked_cut p.2, (D p.1).parked_end p.2⟩)
      k hk
    simpa only [all, across, W, priorFootprint_keys, bornRegion, Finset.filter_biUnion] using hRead
  ext u
  simp only [Finset.mem_inter]
  let slab := slit (base := base) (C := C) (movie := movie) k
  change (u ∈ physical ∪ all ∧ u ∈ slab) ↔ (u ∈ localWorld D physical k ∧ u ∈ slab)
  by_cases hu : u ∈ slab
  · have hW : W.lower + (W.width : ℤ) = W.upper := by have h := W.width_cast; omega
    have hU := (mem_extrudedRegion movie W.lower W.width base u).mp hu
    have ht : across u := ⟨hU.1, hW ▸ hU.2.1⟩
    have read := (Finset.mem_filter (s := all) (p := across) (a := u)).symm
    rw [hFilter] at read
    simp only [Finset.mem_union, Finset.mem_filter, ht, and_true] at read
    simp only [hu, and_true, Finset.mem_union, localWorld, W, read]
  · simp only [hu, and_false]

theorem bornRegion_eq (k : Fin C.count) :
    bornRegion D k.val = Finset.univ.biUnion
      (fun p : Fin (D k).count => ((D k).original p).cells ∪ ((D k).parked p).cells) := by
  classical
  ext u
  simp only [bornRegion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, p⟩, hj, hp⟩
    have e : j = k := Fin.ext hj
    subst j
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨k, p⟩, rfl, hp⟩



/-- All slab certificates use only the current birth and the earlier
parked footprints. Placement in the full world follows from their timing. -/
theorem positiveStage {P : Finset (Box 4)} {scale : ℕ}
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hCount : 0 < C.count)
    (hStep : ∀ k : Fin C.count, ∃ input output : ArrayBoundary P movie scale,
      input.PhaseMatched M (state k.val) ∧ output.PhaseMatched M (state (k.val + 1)) ∧
      PositiveArrayStage base input output
        (localWorld D physical k.val ∩ slit (base := base) (C := C) (movie := movie) k.val)
        (C.cell k.val).lower (C.cell k.val).width) :
    ∃ input output : ArrayBoundary P movie scale,
      input.PhaseMatched M (state 0) ∧ output.PhaseMatched M (state C.count) ∧
      PositiveArrayStage base input output
        (fullWorld D physical ∩ extrudedRegion movie start C.height base) start C.height := by
  classical
  let reserve (k : ℕ) := fullWorld D physical ∩ slit (base := base) (C := C) (movie := movie) k
  have all (k : ℕ) : ∃ input output : ArrayBoundary P movie scale, k < C.count →
      input.PhaseMatched M (state k) ∧ output.PhaseMatched M (state (k + 1)) ∧
      PositiveArrayStage base input output (reserve k) (C.cell k).lower (C.cell k).width := by
    by_cases hk : k < C.count
    · obtain ⟨input, output, hInput, hOutput, hStage⟩ := hStep ⟨k, hk⟩
      dsimp only at hStage
      rw [← fullWorld_cell D physical k hk] at hStage
      exact ⟨input, output, fun _ => ⟨hInput, hOutput, hStage⟩⟩
    · exact ⟨state k, state (k + 1), fun h => (hk h).elim⟩
  choose input output h using all
  let n := C.count - 1
  have hn : n + 1 = C.count := by dsimp only [n]; omega
  have hStages (k : ℕ) (hk : k ≤ n) :
      PositiveArrayStage base (input k) (output k) (reserve k) (C.cell k).lower (C.cell k).width :=
    (h k (by omega)).2.2
  have hCuts (k : ℕ) (hk : k < n) :
      (C.cell (k + 1)).lower = (C.cell k).lower + ((C.cell k).width : ℤ) := by
    have hw := (C.cell k).width_cast
    rw [C.cell_next (by omega)] at hw
    omega
  have hPhase (k : ℕ) (hk : k < n) : (output k).PhaseMatched M (input (k + 1)) :=
    ArrayBoundary.phaseMatched_trans (h k (by omega)).2.1
      (ArrayBoundary.phaseMatched_symm (h (k + 1) (by omega)).1)
  obtain ⟨_, hWhole⟩ := PositiveArrayStage.concat_periodic M hM
    (fun k => (C.cell k).lower) (fun k => (C.cell k).width) input output reserve n hStages
    (fun k hk => C.cell_width_dvd (by omega)) hCuts hPhase
  let elapsed := (Finset.range n).sum (fun k => (C.cell k).width)
  have hElapsed : (M : ℕ) ∣ elapsed :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd ((Finset.mem_range.mp hk).trans_le (by omega)))
  have hLast := ((h n (by omega)).2.1).shiftHeight_left hElapsed
  rw [hn] at hLast
  have hStart := (C.cell_lower hCount).trans C.origin
  have hReserve := C.physicalReserve_biUnion movie base (fullWorld D physical)
  change (Finset.range C.count).biUnion reserve = _ at hReserve
  rw [hn, hStart, hReserve] at hWhole
  exact ⟨input 0, (output n).shiftHeight elapsed, (h 0 hCount).1, hLast, hWhole⟩

end OutsideCellBatch
end ContinuousRectangleTilings.ProjectedArray

end

/-! Build each outside cell from the births already chosen, then assemble
the movie in that same chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}



theorem cellWorld_eq (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (k : Fin C.count) :
    cellWorld physical (priorFootprint D k.val) (D k) = localWorld D physical k.val := by
  simp only [cellWorld, localWorld, bornRegion_eq D k]





theorem positiveStage_of_cellCertificates (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hCount : 0 < C.count)
    (hStep : ∀ k : Fin C.count, CellPositive physical (priorFootprint D k.val) (D k)
      (state k.val) (state (k.val + 1))) :
    ∃ input output : ArrayBoundary P movie scale,
      input.PhaseMatched M (state 0) ∧ output.PhaseMatched M (state C.count) ∧
      PositiveArrayStage base input output
        (fullWorld D physical ∩ extrudedRegion movie start C.height base) start C.height := by
  apply positiveStage D physical state hM hCount
  intro k
  obtain ⟨input, output, hIn, hOut, hTiling, _⟩ := hStep k
  rw [cellWorld_eq D physical k] at hTiling
  exact ⟨input, output, hIn, hOut, hTiling⟩



end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Attach the actual outer cap to the later causal stages. A cap with its
own parks has those bridges in the fixed world of the ordinary chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

theorem fullWorld_before (physical : Finset (Site 4)) (lo : ℤ) (height : ℕ)
    (hEnd : lo + (height : ℤ) ≤ start) :
    fullWorld D physical ∩ extrudedRegion movie lo height base =
      physical ∩ extrudedRegion movie lo height base := by
  ext u
  simp only [fullWorld, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hu | ⟨p, hX | hY⟩, hSlab⟩
    · exact ⟨hu, hSlab⟩
    · have ht := ((originalAt D p).movieCells_mem u).mp hX
      have hlo := ((C.cell_bounds p.1.isLt).1.trans ((D p.1).original_start p.2)).trans ht.1
      have hhi := ((mem_extrudedRegion movie lo height base u).mp hSlab).2.1
      omega
    · have ht := ((parkedAt D p).movieCells_mem u).mp hY
      have hlo := ((C.cell_bounds p.1.isLt).1.trans ((D p.1).parked_start p.2)).trans ht.1
      have hhi := ((mem_extrudedRegion movie lo height base u).mp hSlab).2.1
      omega
  · rintro ⟨hu, hSlab⟩
    exact ⟨Or.inl hu, hSlab⟩

theorem fullWorld_of_emptyChronology (physical : Finset (Site 4)) (hEmpty : C.count = 0) :
    fullWorld D physical = physical := by
  have hKeys : (Finset.univ : Finset (Key D)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p _
    have h := p.1.isLt
    omega
  simp only [fullWorld, hKeys, Finset.biUnion_empty, Finset.union_empty]



/-- The inward right-side chronology is periodic. The final upper cap
can have arbitrary height because it is attached in the actual clock. -/
theorem append_reflected_outerCap {P : Finset (Box 4)} {scale : ℕ}
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hCells : ∀ k : Fin C.count,
      CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)))
    (height : ℕ) (capInput : ArrayBoundary P movie scale)
    (hCapInput : capInput.PhaseMatched M ((state 0).waitingDual M))
    (hCap : PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      (reflectRegion movie 0 physical ∩ extrudedRegion movie (-start) height base) (-start) height) :
    ∃ input : ArrayBoundary P movie scale, input.PhaseMatched M ((state C.count).waitingDual M) ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie scale)
        (reflectRegion movie 0 (fullWorld D physical) ∩
          extrudedRegion movie (-finish) (C.height + height) base)
        (-finish) (C.height + height) := by
  by_cases hEmpty : C.count = 0
  · have hHeight : C.height = 0 := by simp [LiteralMovieChronology.height, hEmpty]
    have hTime : -finish = -start := by have hh := C.height_cast; omega
    rw [hEmpty, hHeight, Nat.zero_add, fullWorld_of_emptyChronology D physical hEmpty, hTime]
    exact ⟨capInput, hCapInput, hCap⟩
  obtain ⟨L, R, hIn, hOut, hStage⟩ :=
    positiveStage_of_cellCertificates D physical state hM (Nat.pos_of_ne_zero hEmpty) hCells
  have hClock : 0 - (start + (C.height : ℤ)) = -finish := by
    have h := C.height_cast
    omega
  have hEnd : -finish + (C.height : ℤ) = -start := by
    have h := C.height_cast
    omega
  have hPeriod : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hInter (U V : Finset (Site 4)) : reflectRegion movie 0 (U ∩ V) =
      reflectRegion movie 0 U ∩ reflectRegion movie 0 V := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hCapWorld : reflectRegion movie 0 (fullWorld D physical) ∩ extrudedRegion movie (-start) height base =
      reflectRegion movie 0 physical ∩ extrudedRegion movie (-start) height base := by
    have h := congrArg (reflectRegion movie 0)
      (fullWorld_before D physical (start - (height : ℤ)) height (by omega))
    have hh : 0 - (start - (height : ℤ) + (height : ℤ)) = -start := by ring
    simpa only [hInter, reflectRegion_movie_extruded, hh] using h
  have hReflected := hStage.reflect 0
  rw [hInter, reflectRegion_movie_extruded, hClock] at hReflected
  have hInput := hOut.reflect_periodic_to_waitingDual M hStage.outputFits hPeriod
  have hOutput := hIn.reflect_periodic_to_waitingDual M hStage.inputFits hPeriod
  rw [← hCapWorld, ← hEnd] at hCap
  have hJoin := hReflected.appendFinal hCap hM hPeriod
    (ArrayBoundary.phaseMatched_trans hOutput (ArrayBoundary.phaseMatched_symm hCapInput))
  rw [← Finset.inter_union_distrib_left, (extrudedRegion_append movie base (-finish) C.height height).2] at hJoin
  exact ⟨R.reflectHeight C.height, hInput, hJoin⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Set each parked connector's actual collector arrival after the
outside was built. Every earlier slab keeps the identical reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
  (Y : Key D → StraightMovieBridge M movie)
  (hOut : ∀ p : Key D, (Y p).outgoing = (parkedAt D p).outgoing)
  (hArrival : ∀ p : Key D, finish ≤ (Y p).arrival)



theorem withCollectorArrivals_before (physical : Finset (Site 4)) (lo : ℤ) (height : ℕ)
    (hEnd : lo + (height : ℤ) ≤ finish) :
    fullWorld (withCollectorArrivals D Y hOut hArrival) physical ∩ extrudedRegion movie lo height base =
      fullWorld D physical ∩ extrudedRegion movie lo height base := by
  let E := withCollectorArrivals D Y hOut hArrival
  let slab := extrudedRegion movie lo height base
  have hY (p : Key D) (u : Site 4) (hu : u ∈ slab) :
      u ∈ (Y p).cells ↔ u ∈ (parkedAt D p).cells := by
    rw [(Y p).movieCells_mem, (parkedAt D p).movieCells_mem, hOut p]
    have hBefore := ((mem_extrudedRegion movie lo height base u).mp hu).2.1.trans_le hEnd
    have hP := (D p.1).parked_end p.2
    have hYN := Int.natCast_nonneg (Y p).arrivalWidth
    have hXN := Int.natCast_nonneg (parkedAt D p).arrivalWidth
    change finish ≤ (parkedAt D p).arrival at hP
    have hN := hArrival p
    have h₁ : u movie < (Y p).arrival + ((Y p).arrivalWidth : ℤ) := by omega
    have h₂ : u movie < (parkedAt D p).arrival + ((parkedAt D p).arrivalWidth : ℤ) := by omega
    simp only [h₁, h₂, true_and]
  ext u
  simp only [fullWorld, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  change (u ∈ physical ∨ ∃ p : Key D, u ∈ (originalAt D p).cells ∨ u ∈ (Y p).cells) ∧ u ∈ slab ↔
    (u ∈ physical ∨ ∃ p : Key D, u ∈ (originalAt D p).cells ∨ u ∈ (parkedAt D p).cells) ∧ u ∈ slab
  constructor
  · rintro ⟨hPhys | ⟨p, hX | hY'⟩, hSlab⟩
    · exact ⟨Or.inl hPhys, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inl hX⟩, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inr ((hY p u hSlab).mp hY')⟩, hSlab⟩
  · rintro ⟨hPhys | ⟨p, hX | hY'⟩, hSlab⟩
    · exact ⟨Or.inl hPhys, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inl hX⟩, hSlab⟩
    · exact ⟨Or.inr ⟨p, Or.inr ((hY p u hSlab).mpr hY')⟩, hSlab⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! The actual upper prefix, with its stable earlier parked lanes, joins
the inward causal suffix. Its exact reflected world is the center-facing
right source family, after retiming the suffix to the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 11500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem wholeBackward_from_actualUpperPrefix_p2mProof_2dbccf0fea00 {scale : ℕ} {start seam : ℤ}
    (C : LiteralMovieChronology start (-S.outsideStart) M) (hSeam : start = -seam)
    (D : ∀ k : Fin C.count, OutsideCellBatch C movie (projectedLatticeBox A movie).finsetCells k)
    (state : ℕ → ArrayBoundary P movie scale)
    {α : Type} (E : Finset α) (capX capY : α → StraightMovieBridge M movie)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hArrive : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    (capInput : ArrayBoundary P movie scale) (capHeight : ℕ)
    (hPhase : capInput.PhaseMatched M ((state 0).waitingDual M))
    (hCapEnd : seam + (capHeight : ℤ) = A.upper movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let capWorld := E.biUnion fun p => (capX p).cells ∪ (capY p).cells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪ capWorld
    let rightKeys := E.disjSum (Finset.univ : Finset (Key D))
    let XR := Sum.elim (fun p => (capX p).reflect 0) (fun p => (originalAt D p).reflect 0)
    let YR := Sum.elim (fun p => (capY p).reflect 0) (fun p => (Y p).reflect 0)
    let streams := rightKeys.biUnion fun p => (XR p).cells ∪ (YR p).cells
    (∀ k : Fin C.count, CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1))) →
    PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ reflectRegion movie 0 capWorld) ∩ extrudedRegion movie seam capHeight base)
      seam capHeight →
    ∃ input : ArrayBoundary P movie scale,
      input.PhaseMatched M ((state C.count).waitingDual M) ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∪ streams) ∩ extrudedRegion movie S.outsideStart S.rightHeight base)
        S.outsideStart S.rightHeight := by
  intro base capWorld physical rightKeys XR YR streams hCells hPrefix
  have hReflection : reflectRegion movie 0 physical = W.wrappedPhysical ∪ reflectRegion movie 0 capWorld := by
    simp only [physical, reflectRegion_union, reflectRegion_involutive]
  have hPrefix' : PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      (reflectRegion movie 0 physical ∩ extrudedRegion movie (-start) capHeight base) (-start) capHeight := by
    simpa only [hSeam, neg_neg, hReflection] using hPrefix
  obtain ⟨input, hInput, hStage⟩ :=
    append_reflected_outerCap D physical state hM hCells capHeight capInput hPhase hPrefix'
  have hHeight : C.height + capHeight = S.rightHeight := by
    have hc := C.height_cast
    have hRight := S.rightHeight_end
    omega
  simp only [neg_neg, hHeight] at hStage
  have hClock : -A.upper movie + (S.rightHeight : ℤ) = -S.outsideStart := by
    have h := S.rightHeight_end
    omega
  have hRetimed := withCollectorArrivals_before D Y hOut hArrive physical
    (-A.upper movie) S.rightHeight hClock.le
  have hInter (U V : Finset (Site 4)) :
      reflectRegion movie 0 (U ∩ V) = reflectRegion movie 0 U ∩ reflectRegion movie 0 V := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hSlab : reflectRegion movie 0 (extrudedRegion movie (-A.upper movie) S.rightHeight base) =
      extrudedRegion movie S.outsideStart S.rightHeight base := by
    rw [reflectRegion_movie_extruded, hClock, zero_sub, neg_neg]
  have hRetimedReflect := congrArg (reflectRegion movie 0) hRetimed
  rw [hInter, hInter, hSlab] at hRetimedReflect
  rw [← hRetimedReflect] at hStage
  have hStreams : streams = reflectRegion movie 0 (capWorld ∪
      Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells) := by
    rw [reflectRegion_union, reflectRegion_biUnion, reflectRegion_biUnion]
    ext u
    simp only [streams, rightKeys, Finset.mem_biUnion, Finset.mem_disjSum,
      Finset.mem_union, Finset.mem_univ, true_and, reflectRegion_union, ← StraightMovieBridge.reflect_cells]
    constructor
    · rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, rfl⟩), hu⟩
      · exact Or.inl ⟨q, hq, hu⟩
      · exact Or.inr ⟨q, hu⟩
    · rintro (⟨q, hq, hu⟩ | ⟨q, hu⟩)
      · exact ⟨Sum.inl q, Or.inl ⟨q, hq, rfl⟩, hu⟩
      · exact ⟨Sum.inr q, Or.inr ⟨q, rfl⟩, hu⟩
  have hWorld : reflectRegion movie 0 (fullWorld (withCollectorArrivals D Y hOut hArrive) physical) =
      W.wrappedPhysical ∪ streams := by
    rw [hStreams, ← reflectRegion_involutive movie 0 W.wrappedPhysical, ← reflectRegion_union]
    congr 1
    change (reflectRegion movie 0 W.wrappedPhysical ∪ capWorld) ∪
        (Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells) =
      reflectRegion movie 0 W.wrappedPhysical ∪
        (capWorld ∪ Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells)
    exact Finset.union_assoc _ _ _
  rw [hWorld] at hStage
  exact ⟨input, hInput, hStage⟩

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.wholeBackward_from_actualUpperPrefix_p2mProof_2dbccf0fea00 := @ContinuousRectangleTilings.ScheduledMovieRealization.wholeBackward_from_actualUpperPrefix_p2mProof_2dbccf0fea00
